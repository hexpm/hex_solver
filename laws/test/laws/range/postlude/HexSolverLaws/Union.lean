module

public import Lynx
public import HexSolverLaws.Range

@[expose] public section

open Lynx

/-!
A model of `HexSolver.Constraints.Range.union/2` on the inputs it merges
itself: two ranges that overlap or touch, and a range with a version it allows
or that is exactly one of its bounds.
-/

namespace HexSolverLaws

open Elixir.HexSolver.Constraints.RangeLawsTest

/-- The maximum of `l` meets the minimum of `r`, and one of them includes it. -/
def touchHi (l r : RM) : Bool :=
  match l.hi, r.lo with
  | some h, some m => vc h m == .eq && (l.ih || r.il)
  | _, _ => false

/-- The minimum of `l` meets the maximum of `r`, and one of them includes it. -/
def touchLo (l r : RM) : Bool :=
  match l.lo, r.hi with
  | some m, some h => vc m h == .eq && (l.il || r.ih)
  | _, _ => false

def touchR (l r : RM) : Bool := touchHi l r || touchLo l r

@[simp] theorem orElse_boolT_false (x : Bool) (bb : Bool) :
    Except.orElse (.ok (boolT x)) (.ok (.atom "false")) bb = .ok (boolT x) := by
  cases x <;> rfl

open Elixir.HexSolver.Constraints in
theorem touch_code (l r : RM) : Range.«edges_touch?/2» l.term r.term = .ok (boolT (touchR l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Range.«edges_touch?/2»]
  hs_maps
  cases hi <;> cases lo' <;> cases lo <;> cases hi' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [touchR, touchHi, touchLo, vc, VS.key]) <;> hs_ord <;> simp

theorem touch_test_code (l r : RM) : «edges_touch?/2» l.term r.term = .ok (boolT (touchR l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [«edges_touch?/2»]
  hs_maps
  cases hi <;> cases lo' <;> cases lo <;> cases hi' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [touchR, touchHi, touchLo, vc, VS.key]) <;> hs_ord <;> simp

/-- `Range.allows_any?/2` on two ranges. -/
def anyR (l r : RM) : Bool := !slower r l && !slower l r

open Elixir.HexSolver.Constraints in
theorem any_code (l r : RM) : Range.«allows_any?/2» l.term r.term = .ok (boolT (anyR l r)) := by
  simp only [Range.«allows_any?/2», Range.«strictly_higher?/2»]
  hs_maps
  simp only [slower_code]
  cases h1 : slower r l <;> cases h2 : slower l r <;> simp [anyR, h1, h2] <;> rfl

/-- The range from the lower minimum to the higher maximum of `l` and `r`. -/
def unionR (l r : RM) : RM :=
  let mn := if alower l r then l else r
  let mx := if ahigher l r then l else r
  ⟨mn.lo, mx.hi, mn.il, mx.ih⟩

set_option linter.unusedSimpArgs false in
open Elixir.HexSolver.Constraints in
theorem union_code (l r : RM) (h : (anyR l r || touchR l r) = true) :
    Range.«union/2» l.term r.term = .ok (unionR l r).term := by
  simp only [Range.«union/2»]
  hs_maps
  simp only [touch_code, any_code, alower_code, ahigher_code]
  hs_bool
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  revert h
  cases touchR ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩ <;> cases anyR ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩ <;>
    simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, imp_false, not_true, forall_const, boolT,
      not_boolT] <;>
    cases hal : alower ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩ <;>
    cases hah : ahigher ⟨lo, hi, il, ih⟩ ⟨lo', hi', il', ih'⟩ <;>
    simp [unionR, hal, hah, Erlang.erlang.«not/1»]

theorem low_union (l r : RM) (v : VS) :
    lowOK (if alower l r then l else r).lo (if alower l r then l else r).il v =
      (lowOK l.lo l.il v || lowOK r.lo r.il v) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ [v.key])
  split <;> rename_i hal <;> revert hal <;> cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    (try simp only [alower, lowOK]) <;> hs_rank <;> intro hal <;> hs_omega

theorem high_union (l r : RM) (v : VS) :
    highOK (if ahigher l r then l else r).hi (if ahigher l r then l else r).ih v =
      (highOK l.hi l.ih v || highOK r.hi r.ih v) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  split <;> rename_i hah <;> revert hah <;> cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro hah <;> hs_omega

theorem gap_slower (l r : RM) (v : VS) (h : slower l r = false) :
    (highOK l.hi l.ih v || lowOK r.lo r.il v) = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ [v.key])
  revert h
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;>
    (try simp only [slower, highOK, lowOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem gap_touchHi (l r : RM) (v : VS) (h : touchHi l r = true) :
    (highOK l.hi l.ih v || lowOK r.lo r.il v) = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ [v.key])
  revert h
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;>
    (try simp only [touchHi, highOK, lowOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem gap_touchLo (l r : RM) (v : VS) (lv : validR l = true) (h : touchLo l r = true)
    (low : lowOK l.lo l.il v = true) (high : highOK r.hi r.ih v = true) : highOK l.hi l.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys hi ++ okeys hi' ++ [v.key])
  revert lv h low high
  cases lo <;> cases hi <;> cases hi' <;> cases il <;> cases ih <;> cases ih' <;>
    (try simp only [touchLo, validR, highOK, lowOK]) <;> hs_rank <;> intro lv h low high <;> hs_omega

/-- A version above `l` and below `r` lies in a gap between them, which
overlapping or touching valid ranges do not have. -/
theorem no_gap (l r : RM) (v : VS) (lv : validR l = true)
    (h : (anyR l r || touchR l r) = true) (low : lowOK l.lo l.il v = true) (high : highOK r.hi r.ih v = true) :
    (highOK l.hi l.ih v || lowOK r.lo r.il v) = true := by
  simp only [anyR, touchR, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨_, s⟩ | t | t
  · exact gap_slower l r v s
  · exact gap_touchHi l r v t
  · simp [gap_touchLo l r v lv t low high]

theorem vc_beq_comm (a b : VS) : (vc a b == .eq) = (vc b a == .eq) := by
  unfold vc; rw [tcmp_swap]; cases tcmp b.key a.key <;> rfl

theorem touchHi_comm (l r : RM) : touchHi r l = touchLo l r := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [touchHi, touchLo]
  cases lo <;> cases hi' <;> (try rfl)
  dsimp only
  rw [vc_beq_comm, Bool.or_comm]

theorem meet_comm (l r : RM) : (anyR r l || touchR r l) = (anyR l r || touchR l r) := by
  have touchLo_comm : touchLo r l = touchHi l r := (touchHi_comm r l).symm
  rw [anyR, anyR, Bool.and_comm, touchR, touchR, touchHi_comm, touchLo_comm, Bool.or_comm (touchLo l r)]

theorem union_model (l r : RM) (v : VS) (lv : validR l = true) (rv : validR r = true)
    (h : (anyR l r || touchR l r) = true) : allowsR (unionR l r) v = (allowsR l v || allowsR r v) := by
  have low := low_union l r v
  have high := high_union l r v
  simp only [unionR, allowsR] at low high ⊢
  rw [low, high]
  have g1 := no_gap l r v lv h
  have g2 := no_gap r l v rv (by rw [meet_comm]; exact h)
  revert g1 g2
  cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
    cases highOK r.hi r.ih v <;> simp

theorem alower_asymm (l r : RM) (h : alower l r = true) : alower r l = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo')
  revert h
  cases lo <;> cases lo' <;> cases il <;> cases il' <;> (try simp only [alower]) <;> hs_rank <;> intro h <;> hs_omega

/-- A valid range keeps valid when its minimum moves down to a lower one. -/
theorem valid_join (a b : RM) (bv : validR b = true) (al : alower b a = false) :
    validR ⟨a.lo, b.hi, a.il, b.ih⟩ = true := by
  obtain ⟨lo, hi, il, ih⟩ := a
  obtain ⟨lo', hi', il', ih'⟩ := b
  hs_keys (okeys lo ++ okeys lo' ++ okeys hi')
  revert bv al
  cases lo <;> cases lo' <;> cases hi' <;> cases il <;> cases il' <;> cases ih' <;>
    (try simp only [alower, validR]) <;> hs_rank <;> intro bv al <;> hs_omega

theorem union_valid (l r : RM) (lv : validR l = true) (rv : validR r = true) : validR (unionR l r) = true := by
  simp only [unionR]
  cases al : alower l r <;> cases ah : ahigher l r <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · exact rv
  · exact valid_join r l lv al
  · exact valid_join l r rv (alower_asymm l r al)
  · exact lv

open Elixir.HexSolver.Constraints in
theorem union_range_allows (left right version : Term)
    (requires : «union_range_allows:requires/3» left right version = .ok Term.true) :
    «union_range_allows:ensures/3» left right version = .ok Term.true := by
  simp only [«union_range_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, hv⟩, meet⟩ := requires
  obtain ⟨l, hl, lv⟩ := range_rm hl
  obtain ⟨r, hr, rv⟩ := range_rm hr
  obtain ⟨w, hw⟩ := version_vs hv
  simp only [hl, hr, bind, Except.bind, any_code, touch_test_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at meet
  have ca := constraint_allows_code (.range (unionR l r)) w
  simp only [CM.term, allowsC, union_model l r w lv rv meet] at ca
  simp only [«union_range_allows:ensures/3», hl, hr, hw, bind, Except.bind, union_code l r meet, ca,
    allows_code, orElse_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

open Elixir.HexSolver.Constraints in
theorem union_range_valid (left right : Term)
    (requires : «union_range_valid:requires/2» left right = .ok Term.true) :
    «union_range_valid:ensures/2» left right = .ok Term.true := by
  simp only [«union_range_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, meet⟩ := requires
  obtain ⟨l, hl, lv⟩ := range_rm hl
  obtain ⟨r, hr, rv⟩ := range_rm hr
  simp only [hl, hr, bind, Except.bind, any_code, touch_test_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at meet
  simp only [«union_range_valid:ensures/2», hl, hr, bind, Except.bind, union_code l r meet, valid_code,
    union_valid l r lv rv]
  rfl

/-! ### A range and a version -/

/-- Exact equality `=:=`, which pinned matches use. -/
def exB (a b : Term) : Bool := Term.equalExact (Term.fuel a b) a b

theorem exact_code (a b : Term) : Erlang.erlang.«=:=/2» a b = .ok (boolT (exB a b)) := by
  unfold Erlang.erlang.«=:=/2» exB
  cases Term.equalExact (Term.fuel a b) a b <;> rfl

/-- `r` with `include_min` set by `Map.update/3`, which shadows the old entry. -/
@[reducible] def RM.minTerm (r : RM) : Term :=
  .map [(.atom "include_min", boolT true), (.atom "include_max", boolT r.ih), (.atom "include_min", boolT r.il),
    (.atom "max", bterm r.hi), (.atom "min", bterm r.lo),
    (.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range")]

/-- `r` with `include_max` set by `Map.update/3`, which shadows the old entry. -/
@[reducible] def RM.maxTerm (r : RM) : Term :=
  .map [(.atom "include_max", boolT true), (.atom "include_max", boolT r.ih), (.atom "include_min", boolT r.il),
    (.atom "max", bterm r.hi), (.atom "min", bterm r.lo),
    (.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range")]

open Elixir.HexSolver.Constraints in
theorem union_version_code (l : RM) (x : VS) :
    Range.«union/2» l.term x.term =
      if allowsR l x then .ok l.term
      else if exB (bterm l.lo) x.term then .ok l.minTerm
      else if exB (bterm l.hi) x.term then .ok l.maxTerm
      else Util.«union/1» (Term.list [l.term, x.term]) := by
  simp only [Range.«union/2»]
  hs_maps
  simp only [allows_code, exact_code]
  obtain ⟨lo, hi, il, ih⟩ := l
  cases allowsR ⟨lo, hi, il, ih⟩ x <;> cases exB (bterm lo) x.term <;> cases exB (bterm hi) x.term <;>
    simp [Term.isMember, Erlang.erlang.«is_map/1», Erlang.maps.«update/3»]

open Elixir.HexSolver.Constraints in
theorem allows_min_code (r : RM) (v : VS) :
    Range.«allows?/2» r.minTerm v.term = .ok (boolT (allowsR { r with il := true } v)) := by
  rw [← allows_code]
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [Range.«allows?/2»]
  hs_maps

open Elixir.HexSolver.Constraints in
theorem allows_max_code (r : RM) (v : VS) :
    Range.«allows?/2» r.maxTerm v.term = .ok (boolT (allowsR { r with ih := true } v)) := by
  rw [← allows_code]
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [Range.«allows?/2»]
  hs_maps

open Elixir.HexSolver.Constraints in
theorem valid_min_code (r : RM) : Range.«valid?/1» r.minTerm = .ok (boolT (validR { r with il := true })) := by
  rw [← valid_code]
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [Range.«valid?/1»]
  hs_maps

open Elixir.HexSolver.Constraints in
theorem valid_max_code (r : RM) : Range.«valid?/1» r.maxTerm = .ok (boolT (validR { r with ih := true })) := by
  rw [← valid_code]
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [Range.«valid?/1»]
  hs_maps

open Elixir.HexSolver.Constraints in
theorem constraint_min_code (r : RM) (v : VS) :
    Elixir.HexSolver.Constraint.«allows?/2» r.minTerm v.term = .ok (boolT (allowsR { r with il := true } v)) := by
  have := allows_min_code r v
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  simp [Elixir.HexSolver.Constraint.«allows?/2», Elixir.HexSolver.Constraint.«impl_for!/1»,
    Elixir.HexSolver.Constraint.«impl_for/1», Elixir.HexSolver.Constraint.HexSolver.Constraints.Range.«allows?/2»,
    Term.getMapKeys]
  exact this

open Elixir.HexSolver.Constraints in
theorem constraint_max_code (r : RM) (v : VS) :
    Elixir.HexSolver.Constraint.«allows?/2» r.maxTerm v.term = .ok (boolT (allowsR { r with ih := true } v)) := by
  have := allows_max_code r v
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  simp [Elixir.HexSolver.Constraint.«allows?/2», Elixir.HexSolver.Constraint.«impl_for!/1»,
    Elixir.HexSolver.Constraint.«impl_for/1», Elixir.HexSolver.Constraint.HexSolver.Constraints.Range.«allows?/2»,
    Term.getMapKeys]
  exact this

theorem edge_code (l : RM) (x : VS) :
    «edge?/2» l.term x.term = .ok (boolT (exB (bterm l.lo) x.term || exB (bterm l.hi) x.term)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  simp only [«edge?/2»]
  hs_maps
  simp only [exact_code, orElse_ok_boolT]

theorem nil_exB (x : VS) : exB (.atom "nil") x.term = false := by
  obtain ⟨a, b, c, p⟩ := x
  simp [exB]
  try (rw [Term.compareExact_step]; simp [Term.Compare.compareStep])

theorem exB_vc {w x : VS} (h : exB w.term x.term = true) : vc w x = .eq := by
  obtain ⟨a, b, c, p⟩ := w
  obtain ⟨a', b', c', p'⟩ := x
  have e := version_eq a b c p a' b' c' p'
  simp only [exB, Term.equalExact_eq_decide, decide_eq_true_eq] at h
  have q := Term.compare_eq_of_compareExact_eq _ _ h
  simp only [Erlang.erlang.«==/2», Term.equal_eq_decide] at e
  simp only [VS.term] at q
  simp only [q, decide_true, ite_true, Except.ok.injEq] at e
  simp only [vc, VS.key]
  by_cases t : tcmp (key a b c p) (key a' b' c' p') = .eq
  · exact t
  · simp [t, Term.«true», Term.«false»] at e

theorem version_allowed (l : RM) (x v : VS) (h : allowsR l x = true) :
    (allowsR l v || vc v x == .eq) = allowsR l v := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys lo ++ okeys hi ++ [x.key, v.key])
  revert h
  cases lo <;> cases hi <;> cases il <;> cases ih <;>
    (try simp only [allowsR, lowOK, highOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem version_min (l : RM) (w x v : VS) (lv : validR l = true) (h : allowsR l x = false)
    (lo : l.lo = some w) (e : vc w x = .eq) :
    allowsR { l with il := true } v = (allowsR l v || vc v x == .eq) := by
  obtain ⟨lo', hi, il, ih⟩ := l
  simp only at lo
  subst lo
  hs_keys (okeys hi ++ [w.key, x.key, v.key])
  revert lv h e
  cases hi <;> cases il <;> cases ih <;>
    (try simp only [allowsR, validR, lowOK, highOK]) <;> hs_rank <;> intro lv h e <;> hs_omega

theorem version_max (l : RM) (w x v : VS) (lv : validR l = true) (h : allowsR l x = false)
    (hi : l.hi = some w) (e : vc w x = .eq) :
    allowsR { l with ih := true } v = (allowsR l v || vc v x == .eq) := by
  obtain ⟨lo, hi', il, ih⟩ := l
  simp only at hi
  subst hi
  hs_keys (okeys lo ++ [w.key, x.key, v.key])
  revert lv h e
  cases lo <;> cases il <;> cases ih <;>
    (try simp only [allowsR, validR, lowOK, highOK]) <;> hs_rank <;> intro lv h e <;> hs_omega

theorem valid_min (l : RM) (lv : validR l = true) : validR { l with il := true } = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  revert lv
  cases lo <;> cases hi <;> simp only [validR] <;> (repeat' split) <;> simp_all

theorem valid_max (l : RM) (lv : validR l = true) : validR { l with ih := true } = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  revert lv
  cases lo <;> cases hi <;> simp only [validR] <;> (repeat' split) <;> simp_all

open Elixir.HexSolver.Constraints in
theorem union_version_model (l : RM) (x v : VS) (lv : validR l = true)
    (near : (allowsR l x || (exB (bterm l.lo) x.term || exB (bterm l.hi) x.term)) = true) :
    ∃ t, Range.«union/2» l.term x.term = .ok t ∧
      Elixir.HexSolver.Constraint.«allows?/2» t v.term = .ok (boolT (allowsR l v || vc v x == .eq)) ∧
      Range.«valid?/1» t = .ok Term.true := by
  rw [union_version_code]
  by_cases a : allowsR l x = true
  · have ca := constraint_allows_code (.range l) v
    simp only [CM.term, allowsC] at ca
    refine ⟨l.term, by simp only [a, ite_true], by rw [ca, version_allowed l x v a], by rw [valid_code, lv]; rfl⟩
  · simp only [a, Bool.false_or] at near
    simp only [a, Bool.false_eq_true, ite_false]
    by_cases m : exB (bterm l.lo) x.term = true
    · obtain ⟨lo, hi, il, ih⟩ := l
      cases lo with
      | none => simp [nil_exB] at m
      | some w =>
        refine ⟨RM.minTerm ⟨some w, hi, il, ih⟩, by simp only [m, ite_true], ?_, by rw [valid_min_code, valid_min _ lv]; rfl⟩
        rw [constraint_min_code, version_min _ w x v lv (by simpa using a) rfl (exB_vc m)]
    · simp only [m, Bool.false_or] at near
      obtain ⟨lo, hi, il, ih⟩ := l
      cases hi with
      | none => simp [nil_exB] at near
      | some w =>
        refine ⟨RM.maxTerm ⟨lo, some w, il, ih⟩, by simp only [m, near, Bool.false_eq_true, ite_true, ite_false], ?_,
          by rw [valid_max_code, valid_max _ lv]; rfl⟩
        rw [constraint_max_code, version_max _ w x v lv (by simpa using a) rfl (exB_vc near)]

theorem elixir_compare (v x : VS) : Elixir.Version.«compare/2» v.term x.term = .ok (ordAtom (vc v x)) := by
  obtain ⟨a, b, c, p⟩ := v
  obtain ⟨a', b', c', p'⟩ := x
  exact version_compare a b c p a' b' c' p'

open Elixir.HexSolver.Constraints in
theorem union_version_allows (left right version : Term)
    (requires : «union_version_allows:requires/3» left right version = .ok Term.true) :
    «union_version_allows:ensures/3» left right version = .ok Term.true := by
  simp only [«union_version_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hx⟩, hv⟩, near⟩ := requires
  obtain ⟨l, hl, lv⟩ := range_rm hl
  obtain ⟨x, hx⟩ := version_vs hx
  obtain ⟨w, hw⟩ := version_vs hv
  simp only [hl, hx, bind, Except.bind, allows_code, edge_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at near
  obtain ⟨t, ht, ta, -⟩ := union_version_model l x w lv near
  simp only [«union_version_allows:ensures/3», hl, hx, hw, bind, Except.bind, ht, ta, allows_code,
    elixir_compare, ordAtom_eq_eq, orElse_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

open Elixir.HexSolver.Constraints in
theorem union_version_valid (left right : Term)
    (requires : «union_version_valid:requires/2» left right = .ok Term.true) :
    «union_version_valid:ensures/2» left right = .ok Term.true := by
  simp only [«union_version_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hx⟩, near⟩ := requires
  obtain ⟨l, hl, lv⟩ := range_rm hl
  obtain ⟨x, hx⟩ := version_vs hx
  simp only [hl, hx, bind, Except.bind, allows_code, edge_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at near
  obtain ⟨t, ht, -, tv⟩ := union_version_model l x x lv near
  simp only [«union_version_valid:ensures/2», hl, hx, bind, Except.bind, ht, tv]

end HexSolverLaws