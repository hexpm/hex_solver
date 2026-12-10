module

public import Lynx
public import HexSolverLaws.Unique

set_option warningAsError true

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.compare/2` on constraints `constraint?/1` accepts that
aren't empty compares their first pieces, as ranges.
-/

namespace HexSolverLaws

open Elixir.HexSolverLaws.Constraints

/-- The first piece of a constraint. -/
def firstP : GM → CM
  | .one c => c
  | .union (p :: _) => p
  | .union [] => .empty

open Elixir.HexSolver in
theorem compare_union_left (p : CM) (ps : List CM) (t : Term) :
    Constraint.«compare/2» (unionL (p :: ps)) t = Constraint.«compare/2» p.term t := by
  rw [Constraint.«compare/2».eq_def]
  simp only [unionL, List.map_cons]
  hs_maps
  rfl

open Elixir.HexSolver in
theorem compare_ver_union (w : VS) (q : CM) (qs : List CM) :
    Constraint.«compare/2» w.term (unionL (q :: qs)) = Constraint.«compare/2» w.term q.term := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  rw [Constraint.«compare/2».eq_def]
  simp only [unionL, List.map_cons, VS.term, ver]
  hs_maps
  rfl

open Elixir.HexSolver in
theorem compare_range_union (l : RM) (q : CM) (qs : List CM) :
    Constraint.«compare/2» l.term (unionL (q :: qs)) = Constraint.«compare/2» l.term q.term := by
  obtain ⟨lo, hi, il, ih, alt⟩ := l
  rw [Constraint.«compare/2».eq_def]
  cases alt <;> simp only [unionL, List.map_cons, RM.term, RM.entries, RM.stdEntries,
    Bool.false_eq_true, ↓reduceIte] <;> hs_maps <;> rfl

theorem piece_of_union {ps : List CM} (h : UnionOK ps) : ∃ p rest, ps = p :: rest ∧ isPiece p = true := by
  obtain ⟨hl, oks, _⟩ := h
  match ps, hl, oks with
  | p :: rest, _, oks => exact ⟨p, rest, rfl, pieceOK_isPiece (oks p List.mem_cons_self)⟩

open Elixir.HexSolver in
theorem compare_one (c : CM) (hc : isPiece c = true) (b : GM) (hb : ValidG b) (eb : isE b = false) :
    Constraint.«compare/2» c.term b.term = .ok (ordAtom (cmpR (toR c) (toR (firstP b)))) := by
  match b, hb with
  | .one .empty, _ => simp [isE] at eb
  | .one .any, h => exact h.elim
  | .one (.ver x), _ => exact compare_pieces c (.ver x) hc rfl
  | .one (.range r), _ => exact compare_pieces c (.range r) hc rfl
  | .union qs, hq =>
    obtain ⟨q, rest, rfl, pq⟩ := piece_of_union hq
    cases c with
    | ver w => rw [GM.term, compare_ver_union]; exact compare_pieces _ q hc pq
    | range l => rw [GM.term, compare_range_union]; exact compare_pieces _ q hc pq
    | _ => simp [isPiece] at hc

open Elixir.HexSolver in
/-- `compare/2` on constraints that aren't empty compares their first pieces. -/
theorem compare_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) (ea : isE a = false) (eb : isE b = false) :
    Constraint.«compare/2» a.term b.term = .ok (ordAtom (cmpR (toR (firstP a)) (toR (firstP b)))) := by
  match a, ha with
  | .one .empty, _ => simp [isE] at ea
  | .one .any, h => exact h.elim
  | .one (.ver w), _ => exact compare_one (.ver w) rfl b hb eb
  | .one (.range l), _ => exact compare_one (.range l) rfl b hb eb
  | .union ps, hp =>
    obtain ⟨p, rest, rfl, pp⟩ := piece_of_union hp
    rw [GM.term, compare_union_left p]
    exact compare_one p pp b hb eb

theorem ne_empty {t : Term} {g : GM} (h : isE g = true → t = .atom "empty")
    (ne : Erlang.erlang.«/=/2» t (.atom "empty") = .ok Term.true) : isE g = false := by
  cases e : isE g
  · rfl
  · rw [h e] at ne; simp [Erlang.erlang.«/=/2»] at ne

end HexSolverLaws
