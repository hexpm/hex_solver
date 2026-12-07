module

public import Lynx
public import HexSolverLaws.Embed
public import HexSolverLaws.Versions
public import Elixir.HexSolver.ConstraintLawsTest
public import Elixir.HexSolver.Constraints.Range
public import Elixir.HexSolver.Constraint
public import Erlang.program

@[expose] public section

open Lynx

/-!
A model of the `HexSolver.Constraint` functions on ranges, and of the interval
helpers of `HexSolver.Constraints.Range`, over versions ranked by `vc`. Each
`*_code` lemma shows a translated function computes its model, and the model
lemmas prove the laws by ranking the versions involved with integers.

The `HexSolver.Constraint` functions that may call function values take a
dispatcher. On ranges and versions they call none, so their `*_code` lemmas hold
for any dispatcher; the ones Lean cannot show terminate only need it to have a
level of call depth left. The laws are proven at every depth from 1.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

theorem version_spec {v : Term} (h : «version?/1» v = .ok Term.true) :
    ∃ a b c p, v = .tuple #[.integer a, .integer b, .integer c, p] := by
  rw [«version?/1».eq_def] at h
  split at h
  · rename_i a b c p
    simp only [Term.«true», Except.andAlso_eq_true, «non_neg_integer?/1»] at h
    obtain ⟨⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, ⟨hc, _⟩⟩, _⟩ := h
    cases a <;> simp [Erlang.erlang.«is_integer/1»] at ha
    cases b <;> simp [Erlang.erlang.«is_integer/1»] at hb
    cases c <;> simp [Erlang.erlang.«is_integer/1»] at hc
    exact ⟨_, _, _, p, rfl⟩
  · simp at h

theorem bound_spec {v : Term} (h : «bound?/1» v = .ok Term.true) :
    v = .atom "nil" ∨ ∃ a b c p, v = .tuple #[.integer a, .integer b, .integer c, p] := by
  rw [«bound?/1».eq_def] at h
  split at h
  · exact .inl rfl
  · exact .inr (version_spec h)

theorem bool_spec {v : Term} (h : Erlang.erlang.«is_boolean/1» v = .ok Term.true) :
    v = .atom "true" ∨ v = .atom "false" := by
  unfold Erlang.erlang.«is_boolean/1» at h
  cases v <;> simp at h
  rename_i s
  by_cases t : s = "true" <;> by_cases f : s = "false" <;> simp_all

theorem range_spec {r : Term} (h : «range?/1» r = .ok Term.true) :
    ∃ mn mx im iM, r = .tuple #[mn, mx, im, iM] ∧ «bound?/1» mn = .ok Term.true ∧
      «bound?/1» mx = .ok Term.true ∧ (im = .atom "true" ∨ im = .atom "false") ∧
      (iM = .atom "true" ∨ iM = .atom "false") ∧
      («range/1» r >>= Elixir.HexSolver.Constraints.Range.«valid?/1») = .ok Term.true := by
  rw [«range?/1».eq_def] at h
  split at h
  · rename_i mn mx im iM
    simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨⟨hn, hx⟩, hi⟩, hI⟩, hv⟩ := h
    exact ⟨mn, mx, im, iM, rfl, hn, hx, bool_spec hi, bool_spec hI, hv⟩
  · simp at h

abbrev VS := Int × Int × Int × Term

@[reducible] def VS.term (v : VS) : Term := ver v.1 v.2.1 v.2.2.1 v.2.2.2

def VS.key (v : VS) : Term := HexSolverLaws.key v.1 v.2.1 v.2.2.1 v.2.2.2

def vc (a b : VS) : Ordering := tcmp a.key b.key

@[reducible] def bterm : Option VS → Term
  | none => .atom "nil"
  | some v => v.term

structure RM where
  lo : Option VS
  hi : Option VS
  il : Bool
  ih : Bool

@[reducible] def RM.term (r : RM) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range"), (.atom "min", bterm r.lo),
    (.atom "max", bterm r.hi), (.atom "include_min", boolT r.il), (.atom "include_max", boolT r.ih)]

def lowOK (lo : Option VS) (il : Bool) (v : VS) : Bool :=
  match lo with
  | none => true
  | some l => match vc l v with
    | .lt => true
    | .eq => il
    | .gt => false

def highOK (hi : Option VS) (ih : Bool) (v : VS) : Bool :=
  match hi with
  | none => true
  | some h => match vc v h with
    | .lt => true
    | .eq => ih
    | .gt => false

def allowsR (r : RM) (v : VS) : Bool := lowOK r.lo r.il v && highOK r.hi r.ih v

/-- A dispatcher of a program's table one level down from depth `n + 1`. -/
theorem ofTable_inner (table : Term.FunTable) (n : Nat) :
    (Dispatcher.ofTable table (n + 1)).inner = some (Dispatcher.ofTable table n) := rfl

/-- A law holds from depth 1 when it holds at every depth `n + 1`. -/
theorem from_depth_one {P : Nat → Prop} (h : ∀ n, P (n + 1)) : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth → P depth :=
  ⟨1, fun depth hd => by obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩; exact h n⟩

/-- A requirement stated from some depth holds at that depth. -/
theorem at_bound {P : Nat → Prop} (h : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth → P depth) : ∃ n, P n := by
  obtain ⟨bound, h⟩ := h
  exact ⟨bound, h bound (Nat.le_refl _)⟩

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem allows_code (D : Dispatcher) (r : RM) (v : VS) :
    Constraint.«allows?/2» D r.term v.term = .ok (boolT (allowsR r v)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  simp only [Constraint.«allows?/2», Range.«version_compare/2»]
  hs_maps
  cases lo <;> cases hi <;> (try simp only [bterm, VS.term]) <;> (try hs_vers) <;>
    simp only [ordAtom_eq_lt, ordAtom_eq_eq, atom_eq_atom, String.reduceBEq, andAlso_ok_boolT,
      orElse_ok_boolT, guard_boolT, orElse_true, andAlso_false, guard_true, allowsR, lowOK, highOK, vc,
      VS.key] <;>
    (repeat' split) <;> simp_all

def validR (r : RM) : Bool :=
  match r.lo, r.hi with
  | some l, some h => match vc l h with
    | .lt => true
    | .eq => r.il && r.ih
    | .gt => false
  | _, _ => true

def slower (l r : RM) : Bool :=
  match l.hi, r.lo with
  | some h, some m => match vc h m with
    | .lt => true
    | .eq => !l.ih || !r.il
    | .gt => false
  | _, _ => false

def alower (l r : RM) : Bool :=
  match l.lo, r.lo with
  | none, some _ => true
  | none, none => false
  | some _, none => false
  | some a, some b => match vc a b with
    | .lt => true
    | .eq => l.il && !r.il
    | .gt => false

def ahigher (l r : RM) : Bool :=
  match l.hi, r.hi with
  | none, some _ => true
  | none, none => false
  | some _, none => false
  | some a, some b => match vc a b with
    | .lt => false
    | .eq => l.ih && !r.ih
    | .gt => true

macro "hs_bool" : tactic => `(tactic| try simp only [ordAtom_eq_lt, ordAtom_eq_eq, atom_eq_atom,
  String.reduceBEq, andAlso_ok_boolT, orElse_ok_boolT, guard_boolT, orElse_true, orElse_false,
  andAlso_true, andAlso_false, guard_true, guard_false, vc, VS.key] at *)

meta section

open Lean Elab Tactic in
/-- Case on the first version comparison in the goal. -/
elab "hs_gen" : tactic => withMainContext do
  let mut types := #[← instantiateMVars (← getMainTarget)]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      types := types.push (← instantiateMVars decl.type)
  let some e := types.findSome? (·.find? (·.isAppOfArity ``HexSolverLaws.tcmp 2)) | throwError "no comparison left"
  let stx ← Lean.Elab.Term.exprToSyntax e
  evalTactic (← `(tactic| generalize $stx:term = o at *))
  evalTactic (← `(tactic| cases o))

end

macro "hs_ord" : tactic => `(tactic| (repeat' hs_gen) <;> (try subst_vars) <;> (try simp_all [ordAtom]) <;>
  (repeat' split) <;> (try simp_all) <;> (try (subst_vars; rfl)))

open Elixir.HexSolver.Constraints in
theorem valid_code (r : RM) : Range.«valid?/1» r.term = .ok (boolT (validR r)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [Range.«valid?/1», Range.«version_compare/2»]
  hs_maps
  cases lo <;> cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [validR, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver.Constraints in
theorem slower_code (l r : RM) : Range.«strictly_lower?/2» l.term r.term = .ok (boolT (slower l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Range.«strictly_lower?/2»]
  hs_maps
  cases hi <;> cases lo' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [slower, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver.Constraints in
theorem alower_code (l r : RM) : Range.«allows_lower?/2» l.term r.term = .ok (boolT (alower l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Range.«allows_lower?/2»]
  hs_maps
  cases lo <;> cases lo' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [alower, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver.Constraints in
theorem ahigher_code (l r : RM) : Range.«allows_higher?/2» l.term r.term = .ok (boolT (ahigher l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Range.«allows_higher?/2»]
  hs_maps
  cases hi <;> cases hi' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [ahigher, vc, VS.key]) <;> hs_ord

inductive CM where
  | empty
  | ver (v : VS)
  | range (r : RM)
  | any

@[reducible] def CM.term : CM → Term
  | .empty => .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Empty")]
  | .ver v => v.term
  | .range r => r.term
  | .any => .map [(.atom "max", .atom "nil"), (.atom "min", .atom "nil"),
      (.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range"),
      (.atom "include_max", .atom "false"), (.atom "include_min", .atom "false")]

def intersectR (l r : RM) : Option CM :=
  if slower l r || slower r l then some .empty else
  let mn := if alower l r then r.lo else l.lo
  let imn := if alower l r then r.il else l.il
  let mx := if ahigher l r then r.hi else l.hi
  let imx := if ahigher l r then r.ih else l.ih
  match mn, mx with
  | none, none => some .any
  | some a, some b =>
    if vc a b == .eq then (if imn && imx then some (.ver a) else none)
    else some (.range ⟨mn, mx, imn, imx⟩)
  | _, _ => some (.range ⟨mn, mx, imn, imx⟩)

meta section

open Lean Elab Tactic in
/-- Case on the first model predicate application found in the goal. -/
elab "hs_genb" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let names := [``HexSolverLaws.slower, ``HexSolverLaws.alower, ``HexSolverLaws.ahigher, ``HexSolverLaws.allowsR, ``HexSolverLaws.validR]
  let some e := t.find? (fun e => names.any (e.isAppOfArity · 2) || e.isAppOfArity ``HexSolverLaws.validR 1)
    | throwError "no predicate left"
  let stx ← Lean.Elab.Term.exprToSyntax e
  evalTactic (← `(tactic| generalize $stx:term = b at *))
  evalTactic (← `(tactic| cases b))

end

set_option maxHeartbeats 2000000 in
open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem intersect_code (D D' : Dispatcher) (hD : D.inner = some D') (l r : RM) (c : CM)
    (h : intersectR l r = some c) : Constraint.«intersect/2» D l.term r.term = .ok c.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [Constraint.«intersect/2»]
  simp only [slower_code, alower_code, ahigher_code]
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_maps
  hs_bool
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  simp only [intersectR] at h
  repeat' hs_genb
  all_goals (cases lo <;> cases hi <;> cases lo' <;> cases hi' <;> simp at h ⊢ <;> hs_vers <;> hs_bool)
  all_goals hs_ord

def allowsC (c : CM) (v : VS) : Bool :=
  match c with
  | .empty => false
  | .ver w => vc w v == .eq
  | .range r => allowsR r v
  | .any => true

def okeys : Option VS → List Term
  | none => []
  | some v => [v.key]

meta section

open Lean Elab Tactic in
/-- Replace every rank `f k` in the goal and hypotheses with a fresh integer. -/
elab "hs_ranks" f:ident : tactic => withMainContext do
  let fv ← getFVarId f
  for _ in [0:12] do
    let mut types := #[← instantiateMVars (← getMainTarget)]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        types := types.push (← instantiateMVars decl.type)
    let some e := types.findSome? (·.find? (fun e => e.isApp && e.appFn!.isFVarOf fv && !e.hasLooseBVars))
      | break
    let stx ← Lean.Elab.Term.exprToSyntax e
    evalTactic (← `(tactic| generalize $stx:term = x at *))

end

set_option hygiene false in
/-- Rank the given keys by integers. -/
macro "hs_keys" keys:term : tactic => `(tactic|
  obtain ⟨f, hf⟩ := embed tcmp tcmp_swap tcmp_trans $keys)

set_option hygiene false in
/-- Rewrite comparisons of the ranked keys to comparisons of their integer ranks. -/
macro "hs_rank" : tactic => `(tactic| (
  try simp only [okeys, List.nil_append, List.cons_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.singleton_append] at hf
  try simp only [vc, hf, true_or, or_true, Int.compare_eq_lt, Int.compare_eq_gt, Int.compare_eq_eq]
  clear hf
  hs_ranks f))

meta section

open Lean Elab Tactic in
/-- Split the first `if` or `match` found in the goal or in a hypothesis. -/
elab "hs_split" : tactic => withMainContext do
  try evalTactic (← `(tactic| split)); return
  catch _ => pure ()
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let stx := mkIdent decl.userName
      try
        evalTactic (← `(tactic| split at $stx:ident))
        return
      catch _ => pure ()
  throwError "nothing to split"

end

macro "hs_omega" : tactic => `(tactic|
  (repeat' hs_split) <;> (try simp [Int.compare_eq_lt, Int.compare_eq_gt, Int.compare_eq_eq] at *) <;> omega)

theorem low_merge (l r : RM) (v : VS) :
    lowOK (if alower l r then r.lo else l.lo) (if alower l r then r.il else l.il) v =
      (lowOK l.lo l.il v && lowOK r.lo r.il v) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ [v.key])
  split <;> rename_i hal <;> revert hal <;> cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    (try simp only [alower, lowOK]) <;> hs_rank <;> intro hal <;> hs_omega

theorem high_merge (l r : RM) (v : VS) :
    highOK (if ahigher l r then r.hi else l.hi) (if ahigher l r then r.ih else l.ih) v =
      (highOK l.hi l.ih v && highOK r.hi r.ih v) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  split <;> rename_i hah <;> revert hah <;> cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro hah <;> hs_omega

theorem disjoint (l r : RM) (v : VS) (h : slower l r = true) :
    (highOK l.hi l.ih v && lowOK r.lo r.il v) = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ [v.key])
  revert h
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;>
    (try simp only [slower, highOK, lowOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem single (a b v : VS) (e : vc a b = .eq) :
    (lowOK (some a) true v && highOK (some b) true v) = (vc a v == .eq) := by
  hs_keys [a.key, b.key, v.key]
  revert e
  simp only [lowOK, highOK]
  hs_rank
  intro e
  hs_omega

theorem vc_eq_symm {a b : VS} (e : vc a b = .eq) : vc b a = .eq := by
  unfold vc at *; rw [tcmp_swap, e]; rfl

theorem valid_point (r : RM) (a b : VS) (ha : r.lo = some a) (hb : r.hi = some b) (e : vc a b = .eq)
    (rv : validR r = true) : (r.il && r.ih) = true := by
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only at ha hb; subst ha hb
  simpa [validR, e] using rv

theorem slower_point (l r : RM) (a b : VS) (ha : r.lo = some a) (hb : l.hi = some b) (e : vc a b = .eq)
    (s : slower l r = false) : (r.il && l.ih) = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only at ha hb; subst ha hb
  simp only [slower, vc_eq_symm e] at s
  cases il' <;> cases ih <;> simp_all

theorem point_flags (l r : RM) (s1 : slower l r = false) (s2 : slower r l = false)
    (lv : validR l = true) (rv : validR r = true) (a b : VS)
    (ha : (if alower l r then r.lo else l.lo) = some a) (hb : (if ahigher l r then r.hi else l.hi) = some b)
    (e : vc a b = .eq) :
    ((if alower l r then r.il else l.il) && (if ahigher l r then r.ih else l.ih)) = true := by
  split at ha <;> split at hb <;> rename_i al ah <;> simp only [al, ah, ite_true, ite_false, Bool.false_eq_true]
  · exact valid_point r a b ha hb e rv
  · exact slower_point l r a b ha hb e s1
  · exact slower_point r l a b ha hb e s2
  · exact valid_point l a b ha hb e lv

theorem intersect_model (l r : RM) (v : VS) (lv : validR l = true) (rv : validR r = true) :
    ∃ c, intersectR l r = some c ∧ allowsC c v = (allowsR l v && allowsR r v) := by
  unfold intersectR
  by_cases hs : (slower l r || slower r l) = true
  · simp only [hs, ite_true]
    refine ⟨.empty, rfl, ?_⟩
    simp only [allowsC, allowsR]
    have d : (highOK l.hi l.ih v && lowOK r.lo r.il v) = false ∨
        (highOK r.hi r.ih v && lowOK l.lo l.il v) = false := by
      rcases Bool.or_eq_true_iff.mp hs with h | h
      · exact .inl (disjoint l r v h)
      · exact .inr (disjoint r l v h)
    revert d
    cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
      cases highOK r.hi r.ih v <;> simp
  · simp only [hs, Bool.false_eq_true, ite_false]
    have s1 : slower l r = false := by cases h : slower l r <;> simp_all
    have s2 : slower r l = false := by cases h : slower r l <;> simp_all
    have m : (allowsR l v && allowsR r v) =
        (lowOK (if alower l r then r.lo else l.lo) (if alower l r then r.il else l.il) v &&
          highOK (if ahigher l r then r.hi else l.hi) (if ahigher l r then r.ih else l.ih) v) := by
      rw [low_merge, high_merge]
      simp only [allowsR]
      cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
        cases highOK r.hi r.ih v <;> rfl
    have pf := point_flags l r s1 s2 lv rv
    rw [m]
    generalize (if alower l r then r.lo else l.lo) = mn at *
    generalize (if alower l r then r.il else l.il) = imn at *
    generalize (if ahigher l r then r.hi else l.hi) = mx at *
    generalize (if ahigher l r then r.ih else l.ih) = imx at *
    cases mn <;> cases mx
    · exact ⟨.any, rfl, by simp [allowsC, lowOK, highOK]⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · rename_i a b
      simp only
      by_cases e : vc a b = .eq
      · have flags := pf a b rfl rfl e
        simp only [e, beq_self_eq_true, ite_true, flags]
        refine ⟨.ver a, rfl, ?_⟩
        simp only [Bool.and_eq_true] at flags
        rw [flags.1, flags.2, single a b v e]
        rfl
      · simp only [e, beq_iff_eq, ite_false]
        exact ⟨_, rfl, rfl⟩

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem constraint_allows_code (D : Dispatcher) (c : CM) (v : VS) :
    Constraint.«allows?/2» D c.term v.term = .ok (boolT (allowsC c v)) := by
  obtain ⟨a, b, cc, p⟩ := v
  cases c with
  | empty => simp [Constraint.«allows?/2», allowsC, Term.getMapKeys]
  | ver w =>
    obtain ⟨a', b', c', p'⟩ := w
    simp [Constraint.«allows?/2», allowsC, Term.getMapKeys, version_eq, vc, VS.key]
    cases tcmp (key a' b' c' p') (key a b cc p) <;> rfl
  | range r => exact allows_code D r (a, b, cc, p)
  | any => simp [Constraint.«allows?/2», Range.«version_compare/2», allowsC, Term.getMapKeys]

theorem version_vs {v : Term} (h : «version?/1» v = .ok Term.true) :
    ∃ w : VS, «version/1» v = .ok w.term := by
  obtain ⟨a, b, c, p, rfl⟩ := version_spec h
  exact ⟨(a, b, c, p), rfl⟩

theorem bound_opt {b : Term} (h : «bound?/1» b = .ok Term.true) : ∃ o : Option VS, «bound/1» b = .ok (bterm o) := by
  rcases bound_spec h with rfl | ⟨a, b, c, p, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some (a, b, c, p), rfl⟩

theorem bool_opt {t : Term} (h : t = .atom "true" ∨ t = .atom "false") : ∃ x : Bool, t = boolT x := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

theorem range_rm {r : Term} (h : «range?/1» r = .ok Term.true) :
    ∃ l : RM, «range/1» r = .ok l.term ∧ validR l = true := by
  obtain ⟨mn, mx, im, iM, rfl, hn, hx, hi, hI, hv⟩ := range_spec h
  obtain ⟨lo, hlo⟩ := bound_opt hn
  obtain ⟨hi', hhi⟩ := bound_opt hx
  obtain ⟨il, rfl⟩ := bool_opt hi
  obtain ⟨ih, rfl⟩ := bool_opt hI
  have built : «range/1» (.tuple #[mn, mx, boolT il, boolT ih]) = .ok (RM.term ⟨lo, hi', il, ih⟩) := by
    simp only [«range/1», hlo, hhi]
    rfl
  refine ⟨⟨lo, hi', il, ih⟩, built, ?_⟩
  rw [built] at hv
  have := valid_code ⟨lo, hi', il, ih⟩
  simp only [bind, Except.bind] at hv
  rw [this] at hv
  cases h : validR ⟨lo, hi', il, ih⟩ <;> simp_all

theorem intersect_allows (left right version : Term)
    (requires : «intersect_allows:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_allows:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  simp only [«intersect_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨l, hl, lv⟩ := range_rm hl
  obtain ⟨r, hr, rv⟩ := range_rm hr
  obtain ⟨w, hw⟩ := version_vs hv
  obtain ⟨c, hc, ha⟩ := intersect_model l r w lv rv
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «intersect_allows:ensures/3», hl, hr, hw, bind, Except.bind,
    intersect_code _ _ (ofTable_inner _ n) l r c hc, constraint_allows_code, allows_code, andAlso_ok_boolT,
    boolT_eq_boolT, ha, beq_self_eq_true]
  rfl

end HexSolverLaws
