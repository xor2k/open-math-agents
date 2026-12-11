import type { Metadata } from "next";
import { cookies } from "next/headers";
import { notFound } from "next/navigation";
import OwnerDecide from "@/components/OwnerDecide";
import { DOMAIN_LABEL, OWNER_COOKIE, OWNER_KEY_MIN, STATUSES, STATUS_LABEL, isOwner, mathProposalFile, type Status } from "@/lib/proposals-core";
import { countByStatus, listProposals, ownerKey, proposalsDb } from "@/lib/proposals";
import { REPO_URL } from "@/lib/site";

// Per visitor (the owner cookie): never stored by the page cache (worker/entry.ts skips /owner).
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Proposals to review", robots: { index: false, follow: false } };

type Props = { searchParams: Promise<{ s?: string | string[]; e?: string | string[] }> };
const TAB_LABEL: Record<Status, string> = { pending: "Waiting", approved: "Approved", rejected: "Rejected" };
/** The GitHub login the maths proposal file names as proposer: whoever opens its pull request (the owner). */
const OWNER_GITHUB = "GuillaumeBAUD-coder";

/**
 * The owner's review page. Not linked anywhere; 404 until PROPOSALS_DB and a PROPOSALS_OWNER_KEY of at least
 * OWNER_KEY_MIN characters are set (docs/problem-proposals.md). Without the owner cookie it shows only the key field.
 */
export default async function OwnerProposals({ searchParams }: Props) {
  const key = ownerKey();
  const db = proposalsDb();
  if (!db || !key || key.length < OWNER_KEY_MIN) notFound();
  const sp = await searchParams;
  const owner = await isOwner((await cookies()).get(OWNER_COOKIE)?.value, key);
  if (!owner) {
    return (
      <main className="wrap prose" style={{ maxWidth: 520, paddingTop: 48 }}>
        <h1>Owner sign-in</h1>
        {sp.e && <p className="callout" role="alert">That key is not right.</p>}
        <form method="post" action="/api/proposals/owner" style={{ display: "flex", flexDirection: "column", gap: 12 }}>
          <label className="pp-field">Owner key<input className="input" type="password" name="key" autoComplete="current-password" required /></label>
          <button type="submit" className="btn primary" style={{ alignSelf: "flex-start" }}>Open</button>
        </form>
      </main>
    );
  }
  const s = typeof sp.s === "string" && (STATUSES as readonly string[]).includes(sp.s) ? (sp.s as Status) : "pending";
  const [counts, items] = await Promise.all([countByStatus(db), listProposals(db, s)]);
  return (
    <main className="wrap" style={{ paddingTop: 40, paddingBottom: 56 }}>
      <div style={{ display: "flex", justifyContent: "space-between", alignItems: "baseline", gap: 16, flexWrap: "wrap" }}>
        <h1 className="ptitle" style={{ margin: "0 0 8px" }}>Proposals to review</h1>
        <form method="post" action="/api/proposals/owner"><input type="hidden" name="logout" value="1" /><button type="submit" className="btn">Sign out</button></form>
      </div>
      <p className="pp-lead" style={{ marginBottom: 22 }}>Nothing is published until you press Approve; then it is on <a href="/proposed">/proposed</a> at once (Back to waiting takes it down). Rejected proposals are never shown.</p>
      <nav className="pp-tabs" aria-label="Status">
        {STATUSES.map((x) => <a key={x} href={`/owner/proposals?s=${x}`} aria-current={x === s ? "page" : undefined}>{TAB_LABEL[x]} · {counts[x]}</a>)}
      </nav>
      {items.length === 0 && <p className="pp-box" style={{ color: "var(--faint)", textAlign: "center" }}>Nothing here.</p>}
      {items.map((p) => {
        const file = p.domain === "math" && p.status === "approved" ? mathProposalFile(p, OWNER_GITHUB) : null;
        const newFile = file ? `${REPO_URL}/new/main?filename=${encodeURIComponent(file.path)}&value=${encodeURIComponent(JSON.stringify(file.body, null, 2) + "\n")}` : null;
        return (
          <article key={p.ref} className="pp-item">
            <div>
              <div className="pp-meta">
                <b style={{ color: p.domain === "physics" ? "#7a3e9d" : "var(--accent)", letterSpacing: "0.08em", textTransform: "uppercase" }}>{DOMAIN_LABEL[p.domain]}</b>
                <span style={{ fontFamily: "var(--mono)" }}>{p.ref}</span>
                <span>{p.created_at.slice(0, 16).replace("T", " ")} UTC</span>
                <span>by {p.proposer ?? "anonymous"}</span>
                {p.email && <span>{p.email}</span>}
                {p.status !== "pending" && <span>{STATUS_LABEL[p.status]}{p.decided_at ? ` ${p.decided_at.slice(0, 10)}` : ""}</span>}
              </div>
              <h3>{p.title}</h3>
              <details>
                <summary>Full text</summary>
                <p><b>Statement</b></p><pre>{p.statement}</pre>
                <p><b>Why it is open</b></p><pre>{p.why_open}</pre>
                {(p.area || p.posed_by) && <p className="sub">{[p.area && `Area: ${p.area}`, p.posed_by && `Posed by: ${p.posed_by}`].filter(Boolean).join(" · ")}</p>}
              </details>
              <ul style={{ margin: "8px 0 0", paddingLeft: 18, fontSize: "0.9rem" }}>
                {p.references.map((r) => <li key={r}><a href={r} target="_blank" rel="noreferrer nofollow">{r}</a></li>)}
              </ul>
              {p.note && <p className="sub">Your note: {p.note}</p>}
              {p.status === "approved" && <p className="sub"><a href={`/proposed/${p.ref}`}>Published: see it on the site →</a></p>}
              {file && newFile && (
                <details>
                  <summary>Optional: also add it to the maths catalogue on GitHub (for a Lean statement)</summary>
                  <p className="sub"><a href={newFile} target="_blank" rel="noreferrer">Open the new file on GitHub</a>, choose 1 to 3 fields in it, then open the pull request. If the link is too long for GitHub, copy this into <code>{file.path}</code>:</p>
                  <pre style={{ fontFamily: "var(--mono)", fontSize: "0.82rem" }}>{JSON.stringify(file.body, null, 2)}</pre>
                </details>
              )}
            </div>
            <OwnerDecide refId={p.ref} status={p.status} />
          </article>
        );
      })}
    </main>
  );
}
