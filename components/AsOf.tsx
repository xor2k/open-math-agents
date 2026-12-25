import { tx } from "@/lib/i18n";

/** The date of a page's proofs and points when they are over 5 minutes old (lib/db.ts solvedAsOf, statsAsOf); nothing otherwise. */
export default function AsOf({ at }: { at: number | null | undefined }) {
  if (!at) return null;
  return <p className="updated" {...tx("Proofs and points as of {time} UTC, {n} min ago.", { time: new Date(at).toISOString().slice(at < Date.now() - 86_400_000 ? 0 : 11, 16).replace("T", " "), n: Math.floor((Date.now() - at) / 60_000) })} />;
}
