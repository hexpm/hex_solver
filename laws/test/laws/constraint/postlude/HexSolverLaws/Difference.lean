module

public import Lynx
public import HexSolverLaws.AnyAll
public import HexSolverLaws.Union

@[expose] public section

open Lynx

/-!
A model of `HexSolver.Constraint.difference/2` on two ranges and on a range and
a version. The parts of a range below and above another range are modeled by
`beforeR` and `afterR`, which also record when the `true = ...` assertions of
`difference/2` would raise; `before_some` and `after_some` show they never do.
`Constraint.allows?/2` on a union of two parts calls itself on each part through
`Enum.any?/2`, a call of a function value that takes one level of call depth.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- Term equality `==` of two bounds. -/
def oeqB : Option VS → Option VS → Bool
  | none, none => true
  | some a, some b => vc a b == .eq
  | _, _ => false

/-- The part of `l` below `r`: `some none` when there is none, and `none` when
an assertion of `difference/2` raises. -/
def beforeR (l r : RM) : Option (Option CM) :=
  if alower l r then
    if oeqB l.lo r.lo then
      match l.lo with
      | some a => if l.il && !r.il then some (some (.ver a)) else none
      | none => none
    else some (some (.range ⟨l.lo, r.lo, l.il, !r.il⟩))
  else some none

/-- The part of `l` above `r`, as `beforeR`. -/
def afterR (l r : RM) : Option (Option CM) :=
  if ahigher l r then
    if oeqB l.hi r.hi then
      match l.hi with
      | some a => if l.ih && !r.ih then some (some (.ver a)) else none
      | none => none
    else some (some (.range ⟨r.hi, l.hi, !r.ih, l.ih⟩))
  else some none

/-- A result of `difference/2`: one constraint, or a union of two. -/
inductive DM where
  | one (c : CM)
  | two (a b : CM)

@[reducible] def DM.term : DM → Term
  | .one c => c.term
  | .two a b => .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Union"),
      (.atom "ranges", Term.list [a.term, b.term])]

/-- The final `cond` of `difference/2` on the parts below and above. -/
def joinD : Option CM → Option CM → DM
  | none, none => .one .empty
  | none, some a => .one a
  | some b, none => .one b
  | some b, some a => .two b a

/-- `difference/2` on two ranges, or `none` when it raises. -/
def diffR (l r : RM) : Option DM :=
  if anyR l r then
    match beforeR l r, afterR l r with
    | some b, some a => some (joinD b a)
    | _, _ => none
  else some (.one (.range l))

meta section

open Lean Elab Tactic in
/-- Case on whether the first version comparison in the goal is `.eq`. -/
elab "hs_eq" : tactic => withMainContext do
  let some e := (← instantiateMVars (← getMainTarget)).find? (·.isAppOfArity ``HexSolverLaws.tcmp 2)
    | throwError "no comparison left"
  let stx ← Lean.Elab.Term.exprToSyntax e
  evalTactic (← `(tactic| by_cases e : $stx:term = .eq <;> simp only [e, beq_self_eq_true, ite_true, ite_false,
    Bool.false_eq_true, reduceCtorEq, beq_iff_eq] at *))

end

theorem map_eq_nil (m : List (Term × Term)) : Erlang.erlang.«==/2» (.map m) (.atom "nil") = .ok Term.false := by
  simp [Erlang.erlang.«==/2»]
  try (rw [Term.compare_step]; simp [Term.Compare.compareStep])

set_option maxHeartbeats 4000000 in
open Elixir.HexSolver in
theorem diff_code (D D' : Dispatcher) (hD : D.inner = some D') (l r : RM) (d : DM) (h : diffR l r = some d) :
    Constraint.«difference/2» D l.term r.term = .ok d.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Constraint.«difference/2»]
  hs_maps
  simp only [any_code, alower_code, ahigher_code]
  hs_bool
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  simp only [diffR, beforeR, afterR] at h
  revert h
  cases anyR ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩
  · simp only [Bool.false_eq_true, ite_false, Option.some.injEq]
    intro h; subst h; rfl
  cases alower ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩ <;> cases ahigher ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩ <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;> intro h
  all_goals (cases lo <;> cases lo' <;> cases hi <;> cases hi' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;>
    hs_bool <;> simp only [Term.«true», Term.«false», oeqB, joinD] at h ⊢ <;> hs_bool)
  all_goals (try simp only [not_boolT, map_eq_nil, Bool.false_eq_true, ite_true, ite_false,
    andAlso_ok_boolT, Term.«false»] at h ⊢)
  all_goals (try (simp only [Option.some.injEq] at h; subst h; rfl))
  all_goals (try (simp at h; done))
  all_goals (repeat' hs_eq)
  all_goals (cases il <;> cases ih <;> cases il' <;> cases ih' <;>
    simp [map_eq_nil, Term.«false»] at h ⊢ <;> (try subst h) <;> (try rfl))

/-- Membership in a part that may be missing. -/
def optC : Option CM → VS → Bool
  | none, _ => false
  | some c, v => allowsC c v

def allowsD (d : DM) (v : VS) : Bool :=
  match d with
  | .one c => allowsC c v
  | .two a b => allowsC a v || allowsC b v

theorem join_allows (b a : Option CM) (v : VS) : allowsD (joinD b a) v = (optC b v || optC a v) := by
  cases b <;> cases a <;> simp [joinD, allowsD, optC, allowsC]

theorem high_flip (b v : VS) (i : Bool) : highOK (some b) (!i) v = !lowOK (some b) i v := by
  hs_keys [b.key, v.key]
  cases i <;> simp only [highOK, lowOK] <;> hs_rank <;> hs_omega

theorem low_flip (b v : VS) (i : Bool) : lowOK (some b) (!i) v = !highOK (some b) i v := by
  hs_keys [b.key, v.key]
  cases i <;> simp only [highOK, lowOK] <;> hs_rank <;> hs_omega

theorem point_low (a b v : VS) (e : vc a b = .eq) :
    (vc a v == .eq) = (lowOK (some a) true v && !lowOK (some b) false v) := by
  hs_keys [a.key, b.key, v.key]
  revert e
  simp only [lowOK]
  hs_rank
  intro e
  hs_omega

theorem point_high (a b v : VS) (e : vc a b = .eq) :
    (vc a v == .eq) = (highOK (some a) true v && !highOK (some b) false v) := by
  hs_keys [a.key, b.key, v.key]
  revert e
  simp only [highOK]
  hs_rank
  intro e
  hs_omega

theorem before_allows (l r : RM) (v : VS) (b : Option CM) (h : beforeR l r = some b) :
    optC b v = (lowOK l.lo l.il v && !lowOK r.lo r.il v) := by
  unfold beforeR at h
  by_cases al : alower l r = true
  · simp only [al, ite_true] at h
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    dsimp only at h ⊢
    cases lo' with
    | none => cases lo <;> simp [alower] at al
    | some y =>
      by_cases q : oeqB lo (some y) = true
      · cases lo with
        | none => simp [oeqB] at q
        | some x =>
          have e : vc x y = .eq := by simpa [oeqB] using q
          simp only [alower, e, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at al
          simp only [q, al, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
          subst h
          simp only [optC, allowsC, al]
          exact point_low x y v e
      · simp only [q, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        simp only [optC, allowsC, allowsR, high_flip]
  · simp only [al, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    cases lw : lowOK l.lo l.il v
    · rfl
    · have := low_sub r l v (by simpa using al) lw
      simp [optC, this]

theorem after_allows (l r : RM) (v : VS) (a : Option CM) (h : afterR l r = some a) :
    optC a v = (highOK l.hi l.ih v && !highOK r.hi r.ih v) := by
  unfold afterR at h
  by_cases ah : ahigher l r = true
  · simp only [ah, ite_true] at h
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    dsimp only at h ⊢
    cases hi' with
    | none => cases hi <;> simp [ahigher] at ah
    | some y =>
      by_cases q : oeqB hi (some y) = true
      · cases hi with
        | none => simp [oeqB] at q
        | some x =>
          have e : vc x y = .eq := by simpa [oeqB] using q
          simp only [ahigher, e, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at ah
          simp only [q, ah, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
          subst h
          simp only [optC, allowsC, ah]
          exact point_high x y v e
      · simp only [q, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        simp only [optC, allowsC, allowsR, low_flip, Bool.and_comm]
  · simp only [ah, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    cases hw : highOK l.hi l.ih v
    · rfl
    · have := high_sub r l v (by simpa using ah) hw
      simp [optC, this]

theorem before_some (l r : RM) : ∃ b, beforeR l r = some b := by
  unfold beforeR
  by_cases al : alower l r = true
  · simp only [al, ite_true]
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    by_cases q : oeqB lo lo' = true
    · simp only [q, ite_true]
      cases lo <;> cases lo' <;> simp [oeqB, alower] at q al ⊢
      rename_i x y
      simp [q] at al
      simp [al]
    · simp [q]
  · simp [al]

theorem after_some (l r : RM) : ∃ a, afterR l r = some a := by
  unfold afterR
  by_cases ah : ahigher l r = true
  · simp only [ah, ite_true]
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    by_cases q : oeqB hi hi' = true
    · simp only [q, ite_true]
      cases hi <;> cases hi' <;> simp [oeqB, ahigher] at q ah ⊢
      rename_i x y
      simp [q] at ah
      simp [ah]
    · simp [q]
  · simp [ah]

theorem diff_some (l r : RM) : ∃ d, diffR l r = some d := by
  unfold diffR
  obtain ⟨b, hb⟩ := before_some l r
  obtain ⟨a, ha⟩ := after_some l r
  split
  · simp [hb, ha]
  · simp

theorem diff_model (l r : RM) (v : VS) (d : DM) (h : diffR l r = some d) :
    allowsD d v = (allowsR l v && !allowsR r v) := by
  unfold diffR at h
  by_cases an : anyR l r = true
  · obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a, ha⟩ := after_some l r
    simp only [an, ite_true, hb, ha, Option.some.injEq] at h
    subst h
    rw [join_allows, before_allows l r v b hb, after_allows l r v a ha]
    simp only [anyR, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at an
    have g1 := gap_slower l r v an.2
    have g2 := gap_slower r l v an.1
    simp only [allowsR]
    revert g1 g2
    cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
      cases highOK r.hi r.ih v <;> simp
  · simp only [an, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    simp only [anyR, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_and, Bool.not_eq_false] at an
    have d : (highOK l.hi l.ih v && lowOK r.lo r.il v) = false ∨ (highOK r.hi r.ih v && lowOK l.lo l.il v) = false := by
      by_cases s : slower r l = true
      · exact .inr (disjoint r l v s)
      · exact .inl (disjoint l r v (by simpa using an (by simpa using s)))
    simp only [allowsD, allowsC, allowsR]
    revert d
    cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
      cases highOK r.hi r.ih v <;> simp

@[reducible] def unionT (a b : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Union"), (.atom "ranges", Term.list [a, b])]

/-- The function value `allows?/2` passes to `Enum.any?/2` calls `allows?/2` one level down. -/
theorem allows_fun (n : Nat) (v h : Term) :
    (Dispatcher.ofTable Erlang.program.fun_table (n + 1)).pure
        (.function false "Elixir.HexSolver.Constraint" "-allows?/2-fun-0-" 1 #[v]) #[h] =
      Elixir.HexSolver.Constraint.«allows?/2» (Dispatcher.ofTable Erlang.program.fun_table n) h v := by
  rfl

open Elixir.HexSolver in
theorem allows_union_code (n : Nat) (a b : CM) (v : VS) :
    Constraint.«allows?/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (unionT a.term b.term) v.term =
      .ok (boolT (allowsC a v || allowsC b v)) := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  simp only [Constraint.«allows?/2», unionT]
  hs_maps
  simp only [Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3», Term.list, allows_fun,
    constraint_allows_code]
  cases allowsC a (v1, v2, v3, v4) <;> cases allowsC b (v1, v2, v3, v4) <;>
    simp [Erlang.erlang.«is_list/1», Erlang.erlang.«not/1», Term.isMember]

theorem allows_diff_code (n : Nat) (d : DM) (v : VS) :
    Elixir.HexSolver.Constraint.«allows?/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) d.term v.term =
      .ok (boolT (allowsD d v)) := by
  cases d with
  | one c => exact constraint_allows_code _ c v
  | two a b => exact allows_union_code n a b v

open Elixir.HexSolver.Constraints in
theorem difference_range_allows (left right version : Term)
    (requires : «difference_range_allows:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_range_allows:ensures/3» Erlang.program.fun_table depth left right version = .ok Term.true := by
  simp only [«difference_range_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨l, hl, -⟩ := range_rm hl
  obtain ⟨r, hr, -⟩ := range_rm hr
  obtain ⟨w, hw⟩ := version_vs hv
  obtain ⟨d, hd⟩ := diff_some l r
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «difference_range_allows:ensures/3», hl, hr, hw, bind, Except.bind,
    diff_code _ _ (ofTable_inner _ n) l r d hd, allows_diff_code, allows_code, not_boolT, andAlso_ok_boolT, boolT_eq_boolT, diff_model l r w d hd,
    beq_self_eq_true]
  rfl

/-- `valid_part?/1`: ranges are valid, other constraints are accepted. -/
def validC : CM → Bool
  | .range r => validR r
  | _ => true

/-- `strictly_lower?/2` on versions and ranges. -/
def slowerC : CM → CM → Bool
  | .ver a, .ver b => vc a b == .lt
  | .range r, .ver b => match r.hi with
    | some h => vc h b == .lt
    | none => false
  | .ver a, .range r => match r.lo with
    | some m => vc a m == .lt
    | none => false
  | .range l, .range r => slower l r
  | _, _ => false

open Elixir.HexSolver.Constraints in
theorem valid_part_code (c : CM) : «valid_part?/1» c.term = .ok (boolT (validC c)) := by
  cases c with
  | empty => simp [«valid_part?/1», validC, Term.getMapKeys]
  | ver w => simp [«valid_part?/1», validC, Term.getMapKeys]
  | range r =>
    have := valid_code r
    obtain ⟨lo, hi, il, ih⟩ := r
    simp [«valid_part?/1», validC, Term.getMapKeys]
    exact this
  | any => simp [«valid_part?/1», validC, Term.getMapKeys, Range.«valid?/1», Range.«version_compare/2»]

open Elixir.HexSolver.Constraints in
theorem slower_vv_code (a b : VS) :
    Range.«strictly_lower?/2» (CM.ver a).term (CM.ver b).term = .ok (boolT (slowerC (.ver a) (.ver b))) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Range.«strictly_lower?/2», CM.term, VS.term]
  hs_maps
  hs_vers
  hs_bool
  simp only [slowerC, vc, VS.key]

open Elixir.HexSolver.Constraints in
theorem slower_rv_code (r : RM) (b : VS) :
    Range.«strictly_lower?/2» (CM.range r).term (CM.ver b).term = .ok (boolT (slowerC (.range r) (.ver b))) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Range.«strictly_lower?/2», CM.term, VS.term]
  hs_maps
  split
  · rename_i heq; simp at heq
  cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;> simp only [slowerC, vc, VS.key] <;>
    hs_ord

open Elixir.HexSolver.Constraints in
theorem slower_vr_code (a : VS) (r : RM) :
    Range.«strictly_lower?/2» (CM.ver a).term (CM.range r).term = .ok (boolT (slowerC (.ver a) (.range r))) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a1, a2, a3, a4⟩ := a
  simp only [Range.«strictly_lower?/2», CM.term, VS.term]
  hs_maps
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  cases lo <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;> simp only [slowerC, vc, VS.key] <;>
    hs_ord

theorem vc_swap (a b : VS) : vc a b = (vc b a).swap := by
  unfold vc; exact tcmp_swap _ _

theorem before_shape (l r : RM) (b : CM) (h : beforeR l r = some (some b)) :
    ∃ y, r.lo = some y ∧ ((∃ x, b = .ver x ∧ vc x y = .eq ∧ r.il = false) ∨
      (b = .range ⟨l.lo, some y, l.il, !r.il⟩ ∧ validR ⟨l.lo, some y, l.il, !r.il⟩ = true)) := by
  unfold beforeR at h
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  by_cases al : alower ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩ = true
  · simp only [al, ite_true] at h
    cases lo' with
    | none => cases lo <;> simp [alower] at al
    | some y =>
      refine ⟨y, rfl, ?_⟩
      by_cases q : oeqB lo (some y) = true
      · cases lo with
        | none => simp [oeqB] at q
        | some x =>
          have e : vc x y = .eq := by simpa [oeqB] using q
          simp only [alower, e, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at al
          simp only [q, al, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
          exact .inl ⟨x, h.symm, e, al.2⟩
      · simp only [q, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        refine .inr ⟨h.symm, ?_⟩
        cases lo with
        | none => rfl
        | some x =>
          simp only [oeqB, beq_iff_eq] at q
          simp only [alower] at al
          simp only [validR]
          revert al q
          cases vc x y <;> simp
  · simp [al] at h

theorem after_shape (l r : RM) (a : CM) (h : afterR l r = some (some a)) :
    ∃ z, r.hi = some z ∧ ((∃ x, a = .ver x ∧ vc x z = .eq ∧ r.ih = false) ∨
      (a = .range ⟨some z, l.hi, !r.ih, l.ih⟩ ∧ validR ⟨some z, l.hi, !r.ih, l.ih⟩ = true)) := by
  unfold afterR at h
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  by_cases ah : ahigher ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩ = true
  · simp only [ah, ite_true] at h
    cases hi' with
    | none => cases hi <;> simp [ahigher] at ah
    | some z =>
      refine ⟨z, rfl, ?_⟩
      by_cases q : oeqB hi (some z) = true
      · cases hi with
        | none => simp [oeqB] at q
        | some x =>
          have e : vc x z = .eq := by simpa [oeqB] using q
          simp only [ahigher, e, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at ah
          simp only [q, ah, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
          exact .inl ⟨x, h.symm, e, ah.2⟩
      · simp only [q, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        refine .inr ⟨h.symm, ?_⟩
        cases hi with
        | none => rfl
        | some x =>
          simp only [oeqB, beq_iff_eq] at q
          simp only [ahigher] at ah
          simp only [validR, vc_swap z x]
          revert ah q
          cases vc x z <;> simp [Ordering.swap]
  · simp [ah] at h

theorem parts_ordered (r : RM) (rv : validR r = true) (b a : CM) (y z : VS) (ly : r.lo = some y)
    (hz : r.hi = some z)
    (hb : (∃ x, b = .ver x ∧ vc x y = .eq ∧ r.il = false) ∨ (∃ lo il, b = .range ⟨lo, some y, il, !r.il⟩))
    (ha : (∃ x, a = .ver x ∧ vc x z = .eq ∧ r.ih = false) ∨ (∃ hi ih, a = .range ⟨some z, hi, !r.ih, ih⟩)) :
    slowerC b a = true := by
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only at ly hz
  subst ly hz
  simp only [validR] at rv
  rcases hb with ⟨x, rfl, ex, hil⟩ | ⟨lo', il', rfl⟩ <;> rcases ha with ⟨w, rfl, ew, hih⟩ | ⟨hi', ih', rfl⟩
  · simp only at hil hih
    subst hil hih
    hs_keys [x.key, y.key, z.key, w.key]
    revert rv ex ew
    simp only [slowerC]
    hs_rank
    intro rv ex ew
    hs_omega
  · simp only at hil
    subst hil
    hs_keys [x.key, y.key, z.key]
    revert rv ex
    simp only [slowerC]
    hs_rank
    intro rv ex
    hs_omega
  · simp only at hih
    subst hih
    hs_keys [y.key, z.key, w.key]
    revert rv ew
    simp only [slowerC]
    hs_rank
    intro rv ew
    hs_omega
  · hs_keys [y.key, z.key]
    revert rv
    cases il <;> cases ih <;> simp only [slowerC, slower, Bool.not_true, Bool.not_false] <;> hs_rank <;> intro rv <;>
      hs_omega

theorem valid_parts_one (c : CM) : «valid_parts?/1» (DM.one c).term = «valid_part?/1» c.term := by
  cases c <;> simp [«valid_parts?/1», Term.getMapKeys]

open Elixir.HexSolver.Constraints in
theorem valid_parts_two (a b : CM) :
    «valid_parts?/1» (DM.two a b).term =
      Except.andAlso (Except.andAlso («valid_part?/1» a.term) («valid_part?/1» b.term) true)
        (Range.«strictly_lower?/2» a.term b.term) true := by
  simp only [DM.term, «valid_parts?/1», Term.list]
  hs_maps

theorem before_valid (l r : RM) (b : CM) (h : beforeR l r = some (some b)) :
    validC b = true ∧ (∃ y, r.lo = some y ∧
      ((∃ x, b = .ver x ∧ vc x y = .eq ∧ r.il = false) ∨ (∃ lo il, b = .range ⟨lo, some y, il, !r.il⟩))) := by
  obtain ⟨y, ly, (⟨x, rfl, e, hil⟩ | ⟨rfl, v⟩)⟩ := before_shape l r b h
  · exact ⟨rfl, y, ly, .inl ⟨x, rfl, e, hil⟩⟩
  · exact ⟨v, y, ly, .inr ⟨_, _, rfl⟩⟩

theorem after_valid (l r : RM) (a : CM) (h : afterR l r = some (some a)) :
    validC a = true ∧ (∃ z, r.hi = some z ∧
      ((∃ x, a = .ver x ∧ vc x z = .eq ∧ r.ih = false) ∨ (∃ hi ih, a = .range ⟨some z, hi, !r.ih, ih⟩))) := by
  obtain ⟨z, hz, (⟨x, rfl, e, hih⟩ | ⟨rfl, v⟩)⟩ := after_shape l r a h
  · exact ⟨rfl, z, hz, .inl ⟨x, rfl, e, hih⟩⟩
  · exact ⟨v, z, hz, .inr ⟨_, _, rfl⟩⟩

theorem part_ver_or_range {c : CM} {y : VS} {i : Bool}
    (h : (∃ x, c = .ver x ∧ vc x y = .eq ∧ i = false) ∨ (∃ lo il, c = .range ⟨lo, some y, il, !i⟩)) :
    (∃ x, c = .ver x) ∨ (∃ r, c = .range r) := by
  rcases h with ⟨x, rfl, -⟩ | ⟨lo, il, rfl⟩
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem part_ver_or_range' {c : CM} {z : VS} {i : Bool}
    (h : (∃ x, c = .ver x ∧ vc x z = .eq ∧ i = false) ∨ (∃ hi ih, c = .range ⟨some z, hi, !i, ih⟩)) :
    (∃ x, c = .ver x) ∨ (∃ r, c = .range r) := by
  rcases h with ⟨x, rfl, -⟩ | ⟨hi, ih, rfl⟩
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨_, rfl⟩

open Elixir.HexSolver.Constraints in
theorem slowerC_code (a b : CM) (ha : (∃ x, a = .ver x) ∨ (∃ r, a = .range r))
    (hb : (∃ x, b = .ver x) ∨ (∃ r, b = .range r)) :
    Range.«strictly_lower?/2» a.term b.term = .ok (boolT (slowerC a b)) := by
  rcases ha with ⟨x, rfl⟩ | ⟨l, rfl⟩ <;> rcases hb with ⟨w, rfl⟩ | ⟨r, rfl⟩
  · exact slower_vv_code x w
  · exact slower_vr_code x r
  · exact slower_rv_code l w
  · exact slower_code l r

theorem diff_valid (l r : RM) (lv : validR l = true) (rv : validR r = true) (d : DM) (h : diffR l r = some d) :
    «valid_parts?/1» d.term = .ok Term.true := by
  unfold diffR at h
  by_cases an : anyR l r = true
  · obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a, ha⟩ := after_some l r
    simp only [an, ite_true, hb, ha, Option.some.injEq] at h
    subst h
    cases b with
    | none =>
      cases a with
      | none => rw [joinD, valid_parts_one, valid_part_code]; rfl
      | some a => rw [joinD, valid_parts_one, valid_part_code, (after_valid l r a ha).1]; rfl
    | some b =>
      cases a with
      | none => rw [joinD, valid_parts_one, valid_part_code, (before_valid l r b hb).1]; rfl
      | some a =>
        obtain ⟨bv, y, ly, bs⟩ := before_valid l r b hb
        obtain ⟨av, z, hz, as⟩ := after_valid l r a ha
        have o := parts_ordered r rv b a y z ly hz
          (by rcases bs with h | ⟨lo, il, e⟩; exact .inl h; exact .inr ⟨lo, il, e⟩)
          (by rcases as with h | ⟨hi, ih, e⟩; exact .inl h; exact .inr ⟨hi, ih, e⟩)
        rw [joinD, valid_parts_two, valid_part_code, valid_part_code,
          slowerC_code b a (part_ver_or_range bs) (part_ver_or_range' as), bv, av, o]
        rfl
  · simp only [an, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    rw [valid_parts_one, valid_part_code]
    simp only [validC, lv]
    rfl

theorem difference_range_valid (left right : Term)
    (requires : «difference_range_valid:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_range_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  simp only [«difference_range_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨l, hl, lv⟩ := range_rm hl
  obtain ⟨r, hr, rv⟩ := range_rm hr
  obtain ⟨d, hd⟩ := diff_some l r
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «difference_range_valid:ensures/2», hl, hr, bind, Except.bind,
    diff_code _ _ (ofTable_inner _ n) l r d hd]
  exact diff_valid l r lv rv d hd

/-! ### A range and a version -/

/-- A range's fields with `min`, `max`, `include_min` and `include_max` given. -/
@[reducible] def rfields (lo hi il ih : Term) : List (Term × Term) :=
  [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range"), (.atom "min", lo), (.atom "max", hi),
    (.atom "include_min", il), (.atom "include_max", ih)]

/-- `%{r | include_min: false}`. -/
@[reducible] def RM.minOff (r : RM) : Term :=
  .map (rfields (bterm r.lo) (bterm r.hi) (.atom "false") (boolT r.ih))

/-- `%{r | include_max: false}`. -/
@[reducible] def RM.maxOff (r : RM) : Term :=
  .map (rfields (bterm r.lo) (bterm r.hi) (boolT r.il) (.atom "false"))

/-- `%{r | max: x, include_max: false}`. -/
@[reducible] def RM.below (r : RM) (x : VS) : Term :=
  .map (rfields (bterm r.lo) x.term (boolT r.il) (.atom "false"))

/-- `%{r | min: x, include_min: false}`. -/
@[reducible] def RM.above (r : RM) (x : VS) : Term :=
  .map (rfields x.term (bterm r.hi) (.atom "false") (boolT r.ih))

/-- `Range.single_version?/1`: both bounds included and equal. -/
def singleR (r : RM) : Bool := r.il && r.ih && oeqB r.lo r.hi

open Elixir.HexSolver.Constraints in
theorem single_code (r : RM) : Range.«single_version?/1» r.term = .ok (boolT (singleR r)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [Range.«single_version?/1»]
  hs_maps
  cases il <;> cases ih <;> simp only [singleR, Bool.false_and, Bool.and_false, Bool.true_and] <;> try rfl
  cases lo <;> cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> simp only [oeqB, vc, VS.key] <;>
    (try rfl)
  generalize tcmp _ _ = o
  cases o <;> rfl

@[simp] theorem truthy_boolT (x : Bool) (bb : Bool) :
    Except.andAlso (Erlang.erlang.«/=/2» (boolT x) (.atom "nil")) (Erlang.erlang.«/=/2» (boolT x) (.atom "false"))
      bb = .ok (boolT x) := by
  cases x <;> simp [Erlang.erlang.«/=/2»]

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem diff_version_code (D D' : Dispatcher) (hD : D.inner = some D') (l : RM) (x : VS) :
    Constraint.«difference/2» D l.term x.term =
      if allowsR l x then
        if singleR l then .ok CM.empty.term
        else if oeqB l.lo (some x) then .ok l.minOff
        else if oeqB l.hi (some x) then .ok l.maxOff
        else .ok (unionT (l.below x) (l.above x))
      else .ok l.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨a, b, c, p⟩ := x
  simp only [Constraint.«difference/2»]
  hs_maps
  split
  · rename_i heq; simp at heq
  simp only [allows_code]
  cases allowsR ⟨lo, hi, il, ih⟩ (a, b, c, p) <;> simp only [boolT, Bool.false_eq_true, ite_true, ite_false]
  all_goals (try rfl)
  simp only [single_code, truthy_boolT, guard_ok_boolT]
  cases singleR ⟨lo, hi, il, ih⟩ <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  all_goals (try rfl)
  cases lo <;> cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;>
    simp only [oeqB, vc, VS.key, Bool.false_eq_true, ite_false, beq_iff_eq] <;>
    (repeat' hs_eq) <;>
    simp [Term.«true», Term.«false», Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Term.mapPut]

open Elixir.HexSolver in
theorem allows_minOff (D : Dispatcher) (r : RM) (v : VS) :
    Constraint.«allows?/2» D r.minOff v.term = .ok (boolT (allowsR { r with il := false } v)) := by
  rw [← allows_code]

open Elixir.HexSolver in
theorem allows_maxOff (D : Dispatcher) (r : RM) (v : VS) :
    Constraint.«allows?/2» D r.maxOff v.term = .ok (boolT (allowsR { r with ih := false } v)) := by
  rw [← allows_code]

open Elixir.HexSolver in
theorem allows_split (n : Nat) (r : RM) (x v : VS) :
    Constraint.«allows?/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (unionT (r.below x) (r.above x))
        v.term =
      .ok (boolT (allowsR { r with hi := some x, ih := false } v || allowsR { r with lo := some x, il := false } v)) :=
  allows_union_code n (.range { r with hi := some x, ih := false }) (.range { r with lo := some x, il := false }) v

theorem minus_min (l : RM) (w x v : VS) (lo : l.lo = some w) (e : vc w x = .eq) (h : allowsR l x = true) :
    allowsR { l with il := false } v = (allowsR l v && !(vc v x == .eq)) := by
  obtain ⟨lo', hi, il, ih⟩ := l
  simp only at lo
  subst lo
  hs_keys (okeys hi ++ [w.key, x.key, v.key])
  revert e h
  cases hi <;> cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro e h <;> hs_omega

theorem minus_max (l : RM) (w x v : VS) (hi : l.hi = some w) (e : vc w x = .eq) (h : allowsR l x = true) :
    allowsR { l with ih := false } v = (allowsR l v && !(vc v x == .eq)) := by
  obtain ⟨lo, hi', il, ih⟩ := l
  simp only at hi
  subst hi
  hs_keys (okeys lo ++ [w.key, x.key, v.key])
  revert e h
  cases lo <;> cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro e h <;> hs_omega

set_option maxHeartbeats 1000000 in
theorem minus_split (l : RM) (x v : VS) (h : allowsR l x = true) :
    (allowsR { l with hi := some x, ih := false } v || allowsR { l with lo := some x, il := false } v) =
      (allowsR l v && !(vc v x == .eq)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys lo ++ okeys hi ++ [x.key, v.key])
  revert h
  cases lo <;> cases hi <;> cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro h <;>
    hs_omega

theorem minus_out (l : RM) (x v : VS) (h : allowsR l x = false) :
    allowsR l v = (allowsR l v && !(vc v x == .eq)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys lo ++ okeys hi ++ [x.key, v.key])
  revert h
  cases lo <;> cases hi <;> cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro h <;>
    hs_omega

/-- A canonical single version range allows only its version. -/
theorem minus_single (l : RM) (x v : VS) (lc : canonR l = true) (s : singleR l = true) (h : allowsR l x = true) :
    (allowsR l v && !(vc v x == .eq)) = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  simp only [singleR, Bool.and_eq_true] at s
  obtain ⟨⟨rfl, rfl⟩, s⟩ := s
  cases lo <;> cases hi <;> simp [canonR, oeqB] at lc s
  rename_i a b
  hs_keys [a.key, b.key, x.key, v.key]
  revert s h
  simp only [allowsR, lowOK, highOK]
  hs_rank
  intro s h
  hs_omega

theorem diff_version_model (n : Nat) (l : RM) (x v : VS) (lc : canonR l = true) :
    ∃ t, Elixir.HexSolver.Constraint.«difference/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) l.term
        x.term = .ok t ∧
      Elixir.HexSolver.Constraint.«allows?/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) t v.term =
        .ok (boolT (allowsR l v && !(vc v x == .eq))) := by
  rw [diff_version_code _ _ (ofTable_inner _ n)]
  by_cases a : allowsR l x = true
  · simp only [a, ite_true]
    by_cases s : singleR l = true
    · simp only [s, ite_true]
      refine ⟨_, rfl, ?_⟩
      rw [constraint_allows_code, minus_single l x v lc s a]
      rfl
    simp only [s, Bool.false_eq_true, ite_false]
    by_cases m : oeqB l.lo (some x) = true
    · obtain ⟨lo, hi, il, ih⟩ := l
      cases lo with
      | none => simp [oeqB] at m
      | some w =>
        refine ⟨_, by simp only [m, ite_true] <;> rfl, ?_⟩
        rw [allows_minOff, minus_min _ w x v rfl (by simpa [oeqB] using m) a]
    · by_cases n : oeqB l.hi (some x) = true
      · obtain ⟨lo, hi, il, ih⟩ := l
        cases hi with
        | none => simp [oeqB] at n
        | some w =>
          refine ⟨_, by simp only [m, n, Bool.false_eq_true, ite_true, ite_false] <;> rfl, ?_⟩
          rw [allows_maxOff, minus_max _ w x v rfl (by simpa [oeqB] using n) a]
      · refine ⟨_, by simp only [m, n, Bool.false_eq_true, ite_false] <;> rfl, ?_⟩
        rw [allows_split, minus_split l x v a]
  · simp only [a, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, ?_⟩
    rw [allows_code, ← minus_out l x v (by simpa using a)]

theorem ne_ordAtom_eq (o : Ordering) :
    Erlang.erlang.«/=/2» (ordAtom o) (.atom "eq") = .ok (boolT !(o == .eq)) := by
  cases o <;> simp [ordAtom, Erlang.erlang.«/=/2»]

open Elixir.HexSolver.Constraints in
theorem difference_version_allows (left right version : Term)
    (requires : «difference_version_allows:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_version_allows:ensures/3» Erlang.program.fun_table depth left right version = .ok Term.true := by
  simp only [«difference_version_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hc⟩, hx⟩, hv⟩ := requires
  obtain ⟨l, hl, -, lc, -, -⟩ := range_canon hl hc
  obtain ⟨x, hx⟩ := version_vs hx
  obtain ⟨w, hw⟩ := version_vs hv
  refine from_depth_one fun n => ?_
  obtain ⟨t, ht, tm⟩ := diff_version_model n l x w lc
  simp only [Lynx.apply_eq, «difference_version_allows:ensures/3», hl, hx, hw, bind, Except.bind, ht, tm, allows_code,
    elixir_compare, ne_ordAtom_eq, andAlso_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl


end HexSolverLaws