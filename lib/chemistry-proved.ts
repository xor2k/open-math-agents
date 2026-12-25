import "server-only";
import type { Proved } from "@/lib/chemistry";
import { getSolvedNear, getStats, getStatsForPage, getStatsKept, solvedAsOf, statsAsOf } from "@/lib/db";
import { solvedIds } from "@/lib/solved-index";

// Which chemistry problems have an accepted Lean proof: read where the mathematics pages read it, the list for the lists
// (as /programs) and the rows of one problem for its page (as app/p/[id]/page.tsx). A read that fails or takes too long
// answers "none": the page then shows the problem as open, as before, never an error.
const orNone = async (read: () => Promise<Proved>, ms = 10_000): Promise<Proved> => {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const none: Proved = new Set();
  try {
    return await Promise.race([read(), new Promise<Proved>((resolve) => { timer = setTimeout(() => resolve(none), ms); })]);
  } catch (e) {
    console.error("chemistry solved read", e);
    return none;
  } finally {
    clearTimeout(timer);
  }
};
/** The solved ids of the whole site. */
export const chemProved = (): Promise<Proved> => orNone(async () => solvedIds((await getStats()).solved));
/** The same for the computer-science lists: the last copy (lib/db.ts getStatsForPage) is good enough there, and no visitor then waits for the ledger. */
export const csProved = (): Promise<Proved> => orNone(async () => solvedIds((await getStatsForPage()).solved));
/** The same for the page /chemistry, from the last copy whatever its age up to 6 h, with its date (24 Dec 2026, lib/db.ts getStatsKept). */
export async function chemProvedKept(): Promise<{ proved: Proved; at: number | null }> {
  let at: number | null = null;
  const proved = await orNone(async () => { const s = await getStatsKept(); at = statsAsOf(s); return solvedIds(s.solved); });
  return { proved, at };
}
/** `id` alone if it is solved. */
export const chemProvedOne = (id: string): Promise<Proved> => orNone(async () => new Set((await getSolvedNear(id)).filter((r) => r.problem_id === id).map(() => id)));
/** The same for its page, from the last copy whatever its age up to 6 h, with its date. */
export async function chemProvedOneKept(id: string): Promise<{ proved: Proved; at: number | null }> {
  let at: number | null = null;
  const proved = await orNone(async () => { const rows = await getSolvedNear(id, true); at = solvedAsOf(rows); return new Set(rows.filter((r) => r.problem_id === id).map(() => id)); });
  return { proved, at };
}
