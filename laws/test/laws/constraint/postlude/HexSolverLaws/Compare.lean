module

public import HexSolverLaws.AnyAll

set_option warningAsError true

@[expose] public section

open Lynx

/-!
Laws about `HexSolver.Constraint.compare/2` and `Range.strictly_lower?/2`, proven
with the model in `HexSolverLaws.Range`. `compare/2` orders ranges by their lower
bound, a missing bound first and an inclusive bound before an exclusive one, which
`cmpR` models. The clauses that take a version are related to the clauses on two
ranges through `pointR`, the range of that single version.
-/

namespace HexSolverLaws

open Elixir.HexSolverLaws.Constraints

/-- The model of `compare/2` on two ranges. -/
def cmpR (l r : RM) : Ordering :=
  match l.lo, r.lo with
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => match vc a b with
    | .lt => .lt
    | .gt => .gt
    | .eq => if l.il == r.il then .eq else if l.il then .lt else .gt

theorem exact_boolT_true (x : Bool) : Erlang.erlang.«=:=/2» (boolT x) (.atom "true") = .ok (boolT x) := by
  cases x <;> simp [Erlang.erlang.«=:=/2»]

open Elixir.HexSolver in
theorem compare_code (l r : RM) : Constraint.«compare/2» l.term r.term = .ok (ordAtom (cmpR l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  rw [Constraint.«compare/2».eq_def]
  hs_maps
  cases lo <;> cases lo' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    simp only [boolT_eq_boolT, exact_boolT_true, guard_ok_boolT] <;>
    (try simp only [cmpR, vc, VS.key]) <;> hs_ord

theorem cmpR_swap (l r : RM) : cmpR l r = (cmpR r l).swap := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  cases lo <;> cases lo' <;> simp only [cmpR] <;> try rfl
  rename_i a b
  have s : vc a b = (vc b a).swap := tcmp_swap _ _
  rw [s]
  cases vc b a <;> cases il <;> cases il' <;> rfl

theorem vc_facts (a b c : VS) :
    (vc a b = .eq → vc a c = vc b c) ∧ (vc b c = .eq → vc a c = vc a b) ∧
      (vc a b = .lt → vc b c = .lt → vc a c = .lt) := by
  hs_keys [a.key, b.key, c.key]
  hs_rank
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rfl
  · rintro rfl; rfl
  · intro h1 h2
    omega

theorem cmpR_trans (a b c : RM) (h1 : cmpR a b ≠ .gt) (h2 : cmpR b c ≠ .gt) :
    cmpR a c = if cmpR a b = .eq then cmpR b c else .lt := by
  obtain ⟨lo, hi, il, ih⟩ := a
  obtain ⟨lo', hi', il', ih'⟩ := b
  obtain ⟨lo'', hi'', il'', ih''⟩ := c
  cases lo <;> cases lo' <;> cases lo'' <;> simp only [cmpR] at h1 h2 ⊢ <;> try (simp_all; done)
  rename_i x y z
  obtain ⟨f1, f2, f3⟩ := vc_facts x y z
  generalize vc x y = o1 at *
  generalize vc y z = o2 at *
  generalize vc x z = o3 at *
  cases o1 <;> cases o2 <;> simp only [reduceCtorEq, forall_const] at f1 f2 f3 <;>
    (try subst o3) <;> cases il <;> cases il' <;> cases il'' <;> simp_all

theorem slower_sound (l r : RM) (v w : VS) (h : slower l r = true) (hv : highOK l.hi l.ih v = true)
    (hw : lowOK r.lo r.il w = true) : vc v w = .lt := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ [v.key, w.key])
  revert h hv hw
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;>
    (try simp only [slower, highOK, lowOK]) <;> hs_rank <;> intro h hv hw <;> hs_omega

theorem ordAtom_eq_ordAtom (a b : Ordering) :
    Erlang.erlang.«==/2» (ordAtom a) (ordAtom b) = .ok (boolT (a == b)) := by
  cases a <;> cases b <;> simp [ordAtom, Erlang.erlang.«==/2»]

theorem ordAtom_ne_gt (o : Ordering) :
    Erlang.erlang.«/=/2» (ordAtom o) (.atom "gt") = .ok (boolT (o != .gt)) := by
  cases o <;> rfl

/-- The range of a pointR version. -/
def pointR (v : VS) : RM := ⟨some v, some v, true, true, false⟩

theorem point_rm {t : Term} (h : «version?/1» t = .ok Term.true) :
    ∃ v : VS, «version/1» t = .ok v.term ∧
      «range/1» (.tuple #[t, t, .atom "true", .atom "true"]) = .ok (pointR v).term := by
  obtain ⟨a, b, c, p, rfl⟩ := version_spec h
  exact ⟨(a, b, c, p), rfl, rfl⟩

/-- The model of `compare/2` on a range and a version. -/
def cmpV (r : RM) (v : VS) : Ordering :=
  match r.lo with
  | none => .lt
  | some a => match vc a v with
    | .lt => .lt
    | .gt => .gt
    | .eq => if r.il then .eq else .gt

open Elixir.HexSolver in
theorem compare_version_code (r : RM) (v : VS) :
    Constraint.«compare/2» r.term v.term = .ok (ordAtom (cmpV r v)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  rw [Constraint.«compare/2».eq_def]
  hs_maps
  cases lo <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    simp only [exact_boolT_true, guard_ok_boolT] <;>
    (try simp only [cmpV, vc, VS.key]) <;> hs_ord

theorem cmpV_single (r : RM) (v : VS) : cmpV r v = cmpR r (pointR v) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases lo <;> simp only [cmpV, cmpR, pointR] <;> try rfl
  rename_i a
  cases vc a v <;> cases il <;> rfl

/-- The model of `strictly_lower?/2` on a range and a version. -/
def slowerRV (r : RM) (v : VS) : Bool :=
  match r.hi with
  | none => false
  | some h => vc h v == .lt

/-- The model of `strictly_lower?/2` on a version and a range. -/
def slowerVR (v : VS) (r : RM) : Bool :=
  match r.lo with
  | none => false
  | some m => vc v m == .lt

open Elixir.HexSolver.Constraints in
theorem slowerRV_code (r : RM) (v : VS) :
    Range.«strictly_lower?/2» r.term v.term = .ok (boolT (slowerRV r v)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  simp only [Range.«strictly_lower?/2»]
  hs_maps
  cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [slowerRV, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver.Constraints in
theorem slowerVR_code (v : VS) (r : RM) :
    Range.«strictly_lower?/2» v.term r.term = .ok (boolT (slowerVR v r)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  simp only [Range.«strictly_lower?/2»]
  hs_maps
  cases lo <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [slowerVR, vc, VS.key]) <;> hs_ord

theorem slowerRV_single (r : RM) (v : VS) (h : slowerRV r v = true) : slower r (pointR v) = true := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases hi <;> simp only [slowerRV, slower, pointR, beq_iff_eq] at h ⊢
  · exact absurd h Bool.false_ne_true
  · rw [h]

theorem slowerVR_single (v : VS) (r : RM) (h : slowerVR v r = true) : slower (pointR v) r = true := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases lo <;> simp only [slowerVR, slower, pointR, beq_iff_eq] at h ⊢
  · exact absurd h Bool.false_ne_true
  · rw [h]

end HexSolverLaws
