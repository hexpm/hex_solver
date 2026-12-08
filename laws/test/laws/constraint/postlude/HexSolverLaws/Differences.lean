module

public import Lynx
public import HexSolverLaws.Intersect

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.difference/2` on constraints of any type.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- A version or a range. -/
def isPiece : CM → Bool
  | .ver _ => true
  | .range _ => true
  | _ => false

/-- `difference/2` on two pieces. -/
def diffP : CM → CM → DM
  | .range l, .range r => (diffR l r).getD (.one .empty)
  | .range l, .ver x => diffV l x
  | .ver w, u => if allowsC u w then .one .empty else .one (.ver w)
  | c, _ => .one c

open Elixir.HexSolver in
theorem diff_ver_code (D D' : Dispatcher) (hD : D.inner = some D') (w : VS) (t : Term) (b : Bool)
    (h : Constraint.«allows?/2» D' t w.term = .ok (boolT b)) :
    Constraint.«difference/2» D w.term t = .ok (if b then CM.empty.term else w.term) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps
  cases b <;> simp [h]

open Elixir.HexSolver in
theorem diff_piece_code (n : Nat) (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x)
    (au : AccOK u) : Constraint.«difference/2» (DT (n + 2)) x.term u.term = .ok (diffP x u).term := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu
  · rename_i w y
    rw [diff_ver_code (DT (n + 2)) (DT (n + 1)) rfl w _ _ (constraint_allows_code _ (.ver y) w)]
    simp only [diffP]
    split <;> rfl
  · rename_i w r
    rw [diff_ver_code (DT (n + 2)) (DT (n + 1)) rfl w _ _ (constraint_allows_code _ (.range r) w)]
    simp only [diffP]
    split <;> rfl
  · rename_i l y
    exact diff_version_code n l y ax au
  · rename_i l r
    obtain ⟨d, hd⟩ := diff_some l r
    rw [diff_code n l r ax au d hd]
    simp [diffP, hd]

theorem diffP_model (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (au : AccOK u)
    (v : VS) (hv : VOK v) : allowsD (diffP x u) v = (allowsC x v && !allowsC u v) := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu
  · rename_i w y
    simp only [diffP]
    by_cases e : vc w v = .eq
    · rw [allowsC_congr (.ver y) w v e]
      cases allowsC (.ver y) v <;> simp [allowsD, allowsC, e]
    · have f : (vc w v == .eq) = false := by simpa using e
      cases allowsC (.ver y) w <;> simp [allowsD, allowsC, f]
  · rename_i w r
    simp only [diffP]
    by_cases e : vc w v = .eq
    · rw [allowsC_congr (.range r) w v e]
      cases allowsC (.range r) v <;> simp [allowsD, allowsC, e]
    · have f : (vc w v == .eq) = false := by simpa using e
      cases allowsC (.range r) w <;> simp [allowsD, allowsC, f]
  · rename_i l y
    have comm : (vc y v == .eq) = (vc v y == .eq) := vc_beq_comm y v
    simp only [diffP, allowsC, comm]
    exact diff_version_model l y v ax au hv
  · rename_i l r
    obtain ⟨d, hd⟩ := diff_some l r
    simp only [diffP, hd, Option.getD_some, allowsC]
    exact diff_model l r v hv ax au d hd

/-! ### The parts of a range minus a range -/

/-- A part of `l`: a normalizable valid piece whose maximum is at most that of `l`. -/
structure PartOK (l : RM) (c : CM) : Prop where
  piece : isPiece c = true
  acc : AccOK c
  valid : validR (toR c) = true
  hi : ∀ v, VOK v → highOK (toR c).hi (toR c).ih v = true → highOK l.hi l.ih v = true

theorem before_hi (l : RM) (y v : VS) (i : Bool) (s : slower l ⟨some y, none, i, false, false⟩ = false)
    (h : highOK (some y) (!i) v = true) : highOK l.hi l.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys hi ++ [y.key, v.key])
  revert s h
  cases hi <;> cases ih <;> cases i <;> (try simp only [slower, highOK]) <;> hs_rank <;> intro s h <;> hs_omega

theorem slower_lo (l r : RM) : slower l r = slower l ⟨r.lo, none, r.il, false, false⟩ := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  rfl

theorem before_part (l r : RM) (gl : okR l) (gr : okR r) (s : slower l r = false) (b : CM)
    (h : beforeR l r = some (some b)) :
    PartOK l b ∧ ∀ v, allowsC b v = true → lowOK r.lo r.il v = false := by
  have below : ∀ v, allowsC b v = true → lowOK r.lo r.il v = false := by
    intro v hv
    have := before_allows l r v (some b) h
    simp only [optC, hv] at this
    cases e : lowOK r.lo r.il v
    · rfl
    · rw [e] at this; simp at this
  refine ⟨?_, below⟩
  have acc := before_acc l r gl.2 gr.2 b h
  obtain ⟨lv, llo, lhi⟩ := gl
  obtain ⟨rv, rlo, rhi⟩ := gr
  unfold beforeR at h
  split at h
  · rename_i al
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    simp only at h llo rlo
    split at h
    · cases lo with
      | none => simp at h
      | some x =>
        simp only at h
        split at h
        · cases h
          rename_i flags
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
          refine ⟨rfl, acc, by simp [toR, pointR, validR, vc_refl], ?_⟩
          intro v _ hv
          simp only [toR, pointR] at hv
          hs_keys (okeys hi ++ [x.key, v.key])
          revert lv hv
          cases hi <;> cases ih <;> (try simp only [validR, highOK]) <;> hs_rank <;> intro lv hv <;> hs_omega
        · simp at h
    · cases h
      cases lo' with
      | none => cases lo <;> simp [alower] at al
      | some y =>
        refine ⟨rfl, acc, ?_, ?_⟩
        · rename_i ne
          simp only [toR]
          hs_keys (okeys lo ++ [y.key])
          revert al ne
          cases lo <;> cases il <;> cases il' <;> (try simp only [alower, validR, oeqB]) <;> hs_rank <;>
            intro al ne <;> hs_omega
        · intro v _ hv
          rw [slower_lo] at s
          exact before_hi _ y v il' s hv
  · simp at h

theorem after_part (l r : RM) (gl : okR l) (gr : okR r) (a : CM) (h : afterR l r = some (some a)) :
    PartOK l a ∧ ahigher l r = true := by
  have acc := after_acc l r gl.2 gr.2 a h
  obtain ⟨lv, llo, lhi⟩ := gl
  obtain ⟨rv, rlo, rhi⟩ := gr
  unfold afterR at h
  split at h
  · rename_i ah
    refine ⟨?_, ah⟩
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    simp only at h lhi rhi
    split at h
    · cases hi with
      | none => simp at h
      | some x =>
        simp only at h
        split at h
        · cases h
          rename_i flags
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
          refine ⟨rfl, acc, by simp [toR, pointR, validR, vc_refl], ?_⟩
          intro v _ hv
          simpa [toR, pointR, flags.1] using hv
        · simp at h
    · cases h
      cases hi' with
      | none => cases hi <;> simp [ahigher] at ah
      | some z =>
        refine ⟨rfl, acc, ?_, fun v _ hv => hv⟩
        · rename_i ne
          simp only [toR]
          hs_keys (okeys hi ++ [z.key])
          revert ah ne
          cases hi <;> cases ih <;> cases ih' <;> (try simp only [ahigher, validR, oeqB]) <;> hs_rank <;>
            intro ah ne <;> hs_omega
  · simp at h

/-- `normalize/1` keeps the versions at or below the maximum of a piece. -/
theorem hi_normC (c : CM) (hc : AccOK c) (ne : (normC c).isEmpty = false) (v : VS) (hv : VOK v)
    (h : highOK (toR (normC c)).hi (toR (normC c)).ih v = true) : highOK (toR c).hi (toR c).ih v = true := by
  cases c with
  | ver w => exact h
  | any => rfl
  | empty => exact hc.elim
  | range r =>
    simp only [normC] at h
    simp only [toR]
    cases e : normR r with
    | range y =>
      rw [e] at h
      simp only [toR] at h
      unfold normR at e
      split at e
      · cases e
      · rename_i mx imx hh
        obtain ⟨-, -, e3, e4⟩ := collapse_range e
        obtain ⟨-, e2, -, -⟩ := collapse_range e
        rw [e2, e4] at h
        rw [← (normHi_some r.hi r.ih hc.2 mx imx hh).2 v hv]
        exact h
    | ver x =>
      rw [e] at h
      have xk := normR_ver_ok r hc x e
      have ax := allows_normR r hc.1 hc.2 x xk
      rw [e] at ax
      simp only [allowsC, vc_refl, beq_self_eq_true] at ax
      have hx : highOK r.hi r.ih x = true := by
        simp only [allowsR] at ax; exact ((Bool.and_eq_true _ _).mp ax.symm).2
      simp only [toR, pointR, highOK] at h
      cases e2 : vc v x
      · exact highOK_mono hx e2
      · rw [highOK_congr _ _ e2]; exact hx
      · rw [e2] at h; cases h
    | empty => simp [normC, e, CM.isEmpty] at ne
    | any => exact absurd e (normR_ne_any r)

theorem canonP_isPiece {c : CM} (h : CanonP c) : isPiece c = true := by
  cases c <;> first | rfl | exact h.elim

theorem canonP_acc {c : CM} (h : CanonP c) : AccOK c := by
  cases c with
  | ver x => exact h
  | range y => exact h.2
  | _ => exact h.elim

theorem canonP_validR {c : CM} (h : CanonP c) : validR (toR c) = true := by
  cases c with
  | ver x => simp [toR, pointR, validR, vc_refl]
  | range y => exact canonP_valid (.range y) h
  | _ => exact h.elim

/-- A part `normalize/1` keeps nonempty is a part. -/
theorem norm_part {l : RM} {c : CM} (h : PartOK l c) (ne : (normC c).isEmpty = false) : PartOK l (normC c) := by
  have cp : CanonP (normC c) := by
    rcases normC_canon c h.acc with e | e
    · rw [e] at ne; cases ne
    · exact e
  exact ⟨canonP_isPiece cp, canonP_acc cp, canonP_validR cp,
    fun v hv hh => h.hi v hv (hi_normC c h.acc ne v hv hh)⟩

/-! ### `do_difference/3` -/

theorem append_list (l m : List Term) :
    Erlang.erlang.«++/2» (Term.list l) (Term.list m) = .ok (Term.list (l ++ m)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show Erlang.erlang.«++/2» (.cons x (Term.list xs)) (Term.list m) = _
    simp [Erlang.erlang.«++/2», ih]

/-- A step of `do_difference/3` on the heads of both lists. -/
inductive DStep where
  | dropR
  | pushL
  | split (f l : CM)
  | keep (c : RM)
  | push (c : RM)
  | drop

/-- The step of `do_difference/3` on the difference of two overlapping heads. -/
def stepOf (d : DM) (r : RM) : DStep :=
  match d with
  | .two f l => .split f l
  | .one .empty => .drop
  | .one c => if ahigher (toR c) r then .keep (toR c) else .push (toR c)

def dstep (x : CM) (r : RM) : DStep :=
  if slowerC (.range r) x then .dropR
  else if slowerC x (.range r) then .pushL
  else stepOf (diffP x (.range r)) r

theorem stepOf_one (c : CM) (r : RM) (hc : isPiece c = true) :
    stepOf (.one c) r = if ahigher (toR c) r then .keep (toR c) else .push (toR c) := by
  cases c <;> simp [isPiece] at hc <;> rfl

/-- `maybe_to_range/1` on a result of `difference/2`. -/
def mtr : DM → DM
  | .one (.ver w) => .one (.range (pointR w))
  | d => d

open Elixir.HexSolver in
theorem maybe_to_range_code (d : DM) : Constraint.«maybe_to_range/1» d.term = .ok (mtr d).term := by
  match d with
  | .one .empty => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr]
  | .one (.ver w) => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr, Constraint.«to_range/1», pointR]
  | .one (.range r) => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr]
  | .one .any => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr]
  | .two a b => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr]

/-- The shapes `difference/2` returns on pieces. -/
def shapeD : DM → Bool
  | .one .any => false
  | .one _ => true
  | .two a b => isPiece a && isPiece b

theorem dmOf_shape (cs : List CM) (h : ∀ c ∈ cs, AccOK c) : shapeD (dmOf (fromLs cs)) = true := by
  have canon := fromLs_canon cs h
  generalize fromLs cs = ps at canon
  match ps with
  | [] => rfl
  | [c] =>
    have := canon c (by simp)
    cases c <;> first | rfl | exact this.elim
  | a :: b :: _ =>
    simp [dmOf, shapeD, canonP_isPiece (canon a (by simp)), canonP_isPiece (canon b (by simp))]

theorem diffR_shape (l r : RM) (lk : l.ok) (rk : r.ok) (d : DM) (h : diffR l r = some d) : shapeD d = true := by
  unfold diffR at h
  split at h
  · obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a, ha⟩ := after_some l r
    simp only [hb, ha, Option.some.injEq] at h
    subst h
    exact dmOf_shape _ (parts_ok l r lk rk b a hb ha)
  · simp only [Option.some.injEq] at h; subst h; rfl

theorem diffP_shape (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (au : AccOK u) :
    shapeD (diffP x u) = true := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu <;> simp only [diffP]
  · split <;> rfl
  · split <;> rfl
  · rename_i l y
    unfold diffV
    split
    · split
      · rfl
      · split
        · rename_i m
          cases e : normR { l with il := false } with
          | any => exact absurd e (normR_ne_any _)
          | _ => rfl
        · split
          · cases e : normR { l with ih := false } with
            | any => exact absurd e (normR_ne_any _)
            | _ => rfl
          · apply dmOf_shape
            intro c hc
            simp at hc
            rcases hc with rfl | rfl
            · exact ⟨ax.1, au⟩
            · exact ⟨au, ax.2⟩
    · rfl
  · rename_i l r
    obtain ⟨d, hd⟩ := diff_some l r
    simp only [hd, Option.getD_some]
    exact diffR_shape l r ax au d hd

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem do_difference_step (D D' : Dispatcher) (hD : D.inner = some D') (m : Nat) (hm : D' = DT (m + 2))
    (x : CM) (hx : isPiece x = true) (ax : AccOK x) (r : RM) (rk : r.ok) (L : List CM) (R : List RM)
    (acc : List CM) :
    Constraint.«do_difference/3» D (Term.list ((x :: L).map CM.term)) (Term.list ((r :: R).map RM.term))
        (Term.list (acc.map CM.term)) =
      match dstep x r with
      | .dropR => Constraint.«do_difference/3» D' (Term.list ((x :: L).map CM.term)) (Term.list (R.map RM.term))
          (Term.list (acc.map CM.term))
      | .pushL => Constraint.«do_difference/3» D' (Term.list (L.map CM.term))
          (Term.list ((r :: R).map RM.term)) (Term.list ((x :: acc).map CM.term))
      | .split f l => Constraint.«do_difference/3» D' (Term.list ((l :: L).map CM.term))
          (Term.list (R.map RM.term)) (Term.list ((f :: acc).map CM.term))
      | .keep c => Constraint.«do_difference/3» D' (Term.list ((.range c :: L).map CM.term))
          (Term.list (R.map RM.term)) (Term.list (acc.map CM.term))
      | .push c => Constraint.«do_difference/3» D' (Term.list (L.map CM.term))
          (Term.list ((r :: R).map RM.term)) (Term.list ((.range c :: acc).map CM.term))
      | .drop => Constraint.«do_difference/3» D' (Term.list (L.map CM.term))
          (Term.list ((r :: R).map RM.term)) (Term.list (acc.map CM.term)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD hm
  rw [Constraint.«do_difference/3».eq_def]
  simp only [List.map_cons]
  have sl1 := slowerC_code (.range r) x (.inr ⟨r, rfl⟩) (by
    cases x <;> simp [isPiece] at hx
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩)
  have sl2 := slowerC_code x (.range r) (by
    cases x <;> simp [isPiece] at hx
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩) (.inr ⟨r, rfl⟩)
  simp only [CM.term] at sl1 sl2
  have dc := diff_piece_code m x (.range r) hx rfl ax rk
  simp only [CM.term] at dc
  simp only [sl1, Constraints.Range.«strictly_higher?/2», sl2, dstep, stepOf]
  cases h1 : slowerC (.range r) x
  · cases h2 : slowerC x (.range r)
    · simp only [dc]
      simp only [Erlang.erlang.«/=/2», boolT, bind, Except.bind]
      simp
      have shape := diffP_shape x (.range r) hx rfl ax rk
      generalize diffP x (.range r) = d at shape
      rw [maybe_to_range_code d]
      rcases d with c | ⟨a, b⟩
      · cases c with
        | empty => simp [mtr, Term.getMapKeys]
        | any => simp [shapeD] at shape
        | ver w =>
          simp [mtr, Term.getMapKeys, ahigher_code, toR]
          by_cases h : ahigher (pointR w) r = true
          · simp [h]
          · simp at h; simp [h]
        | range c =>
          simp [mtr, Term.getMapKeys, ahigher_code, toR]
          by_cases h : ahigher c r = true
          · simp [h]
          · simp at h; simp [h]
      · simp [mtr, Term.getMapKeys]
    · simp [Erlang.erlang.«/=/2»]
  · simp [Erlang.erlang.«/=/2»]

open Elixir.HexSolver in
theorem do_difference_right_nil (D D' : Dispatcher) (hD : D.inner = some D') (n : Nat) (hn : D' = DT (n + 1))
    (L acc : List CM) (ok : ∀ c ∈ acc.reverse ++ L, AccOK c) :
    Constraint.«do_difference/3» D (Term.list (L.map CM.term)) .nil (Term.list (acc.map CM.term)) =
      .ok (fromL (acc.reverse ++ L)).term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD hn
  have fl := from_list_gm_code n (acc.reverse ++ L) ok
  rw [List.map_append, List.map_reverse] at fl
  rw [Constraint.«do_difference/3».eq_def]
  simp [reverse_list, append_list, fl]

open Elixir.HexSolver in
theorem do_difference_left_nil (D D' : Dispatcher) (hD : D.inner = some D') (n : Nat) (hn : D' = DT (n + 1))
    (r : RM) (R : List RM) (acc : List CM) (ok : ∀ c ∈ acc, AccOK c) :
    Constraint.«do_difference/3» D .nil (Term.list ((r :: R).map RM.term)) (Term.list (acc.map CM.term)) =
      .ok (fromL acc.reverse).term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD hn
  have fl := from_list_gm_code n acc.reverse (fun c hc => ok c (List.mem_reverse.mp hc))
  rw [List.map_reverse] at fl
  rw [Constraint.«do_difference/3».eq_def]
  simp [reverse_list, fl]

/-- A piece `do_difference/3` handles: normalizable, with a valid range. -/
def PieceG (y : CM) : Prop := isPiece y = true ∧ AccOK y ∧ validR (toR y) = true

theorem pieceG_good {y : CM} (h : PieceG y) : okR (toR y) := by
  obtain ⟨p, a, v⟩ := h
  cases y <;> simp [isPiece] at p
  · exact ok_point _ a
  · exact ⟨v, a⟩

theorem allows_toR' (c : CM) (h : isPiece c = true) (v : VS) : allowsR (toR c) v = allowsC c v := by
  cases c <;> simp [isPiece] at h
  · exact allows_point _ v
  · rfl

theorem slowerC_toR' (p q : CM) (hp : isPiece p = true) (hq : isPiece q = true) (h : slowerC p q = true) :
    slower (toR p) (toR q) = true := by
  cases p <;> simp [isPiece] at hp <;> cases q <;> simp [isPiece] at hq
  · rename_i a b
    simp only [slowerC, beq_iff_eq] at h
    simp [toR, pointR, slower, h]
  · rename_i a r
    apply slowerVR_single
    revert h
    simp only [slowerC, slowerVR, toR]
    cases r.lo <;> simp
  · rename_i r b
    apply slowerRV_single
    revert h
    simp only [slowerC, slowerRV, toR]
    cases r.hi <;> simp
  · exact h

/-- The maximum of `c` is at most that of `x`. -/
def HiLE (c x : RM) : Prop := ∀ v, VOK v → highOK c.hi c.ih v = true → highOK x.hi x.ih v = true

/-- What a step of `do_difference/3` knows about its result. -/
def StepFacts (x : CM) (r : RM) : DStep → Prop
  | .dropR => slower r (toR x) = true
  | .pushL => slower (toR x) r = true
  | .split f l => PieceG f ∧ PieceG l ∧ (∀ v, VOK v → allowsC f v = true → lowOK r.lo r.il v = false) ∧
      ahigher (toR x) r = true ∧ HiLE (toR l) (toR x) ∧
      ∀ v, VOK v → (allowsC f v || allowsC l v) = (allowsC x v && !allowsR r v)
  | .keep c => PieceG (.range c) ∧ HiLE c (toR x) ∧ ahigher c r = true ∧
      ∀ v, VOK v → allowsR c v = (allowsC x v && !allowsR r v)
  | .push c => PieceG (.range c) ∧ ahigher c r = false ∧
      ∀ v, VOK v → allowsR c v = (allowsC x v && !allowsR r v)
  | .drop => ∀ v, VOK v → (allowsC x v && !allowsR r v) = false

theorem part_pieceG {l : RM} {c : CM} (h : PartOK l c) : PieceG c := ⟨h.piece, h.acc, h.valid⟩

theorem part_range {l : RM} {c : CM} (h : PartOK l c) : PieceG (.range (toR c)) := by
  refine ⟨rfl, ?_, h.valid⟩
  exact (pieceG_good (part_pieceG h)).2

/-- The facts of a step whose difference is one piece. -/
theorem one_facts (x c : CM) (r : RM) (pc : PieceG (.range (toR c))) (hi : HiLE (toR c) (toR x))
    (hc : isPiece c = true) (model : ∀ v, VOK v → allowsC c v = (allowsC x v && !allowsR r v)) :
    StepFacts x r (if ahigher (toR c) r then .keep (toR c) else .push (toR c)) := by
  have m : ∀ v, VOK v → allowsR (toR c) v = (allowsC x v && !allowsR r v) := fun v hv => by
    rw [allows_toR' c hc, model v hv]
  split
  · rename_i ah; exact ⟨pc, hi, ah, m⟩
  · rename_i ah; exact ⟨pc, by simpa using ah, m⟩

/-- The step of a part that `normalize/1` keeps. -/
theorem part_facts (x : CM) (r : RM) (l : RM) (hl : l = toR x) (c : CM) (pc : PartOK l c)
    (ne : (normC c).isEmpty = false)
    (model : ∀ v, VOK v → allowsC (normC c) v = (allowsC x v && !allowsR r v)) :
    StepFacts x r (stepOf (.one (normC c)) r) := by
  subst hl
  have np := norm_part pc ne
  rw [stepOf_one _ r np.piece]
  exact one_facts x (normC c) r (part_range np) np.hi np.piece model

theorem step_facts (x : CM) (r : RM) (hx : PieceG x) (gr : okR r) : StepFacts x r (dstep x r) := by
  unfold dstep
  by_cases h1 : slowerC (.range r) x = true
  · simp only [h1, ite_true, StepFacts]
    exact slowerC_toR' (.range r) x rfl hx.1 h1
  simp only [h1, Bool.false_eq_true, ite_false]
  by_cases h2 : slowerC x (.range r) = true
  · simp only [h2, ite_true, StepFacts]
    exact slowerC_toR' x (.range r) hx.1 rfl h2
  simp only [h2, Bool.false_eq_true, ite_false]
  have model := diffP_model x (.range r) hx.1 rfl hx.2.1 gr.2
  have gx := pieceG_good hx
  obtain ⟨px, ax, vx⟩ := hx
  cases x with
  | ver w =>
    simp only [diffP] at model ⊢
    by_cases a : allowsR r w = true
    · simp only [allowsC, a, ite_true, stepOf, StepFacts]
      intro v hv
      have := model v hv
      simp only [allowsC, a, ite_true, allowsD] at this
      exact this.symm
    · simp only [allowsC, a, Bool.false_eq_true, ite_false, stepOf_one (.ver w) r rfl]
      refine one_facts (.ver w) (.ver w) r ⟨rfl, ⟨ax, ax⟩, vx⟩ (fun v _ h => h) rfl (fun v hv => ?_)
      have := model v hv
      simp only [allowsC, a, Bool.false_eq_true, ite_false, allowsD] at this
      exact this
  | range l =>
    have an : anyR l r = true := by
      simp only [slowerC, Bool.not_eq_true] at h1 h2
      simp [anyR, h1, h2]
    have s : slower l r = false := by simpa [slowerC] using h2
    obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a, ha⟩ := after_some l r
    have hd : diffR l r = some (joinD b a) := by simp [diffR, an, hb, ha]
    simp only [diffP, hd, Option.getD_some] at model ⊢
    have mdl : ∀ ps : List CM, fromLs (partsL b a) = ps → ∀ v, VOK v →
        allowsD (dmOf ps) v = (allowsC (.range l) v && !allowsR r v) := by
      intro ps e v hv; rw [← e]; exact model v hv
    unfold joinD
    cases b with
    | none =>
      cases a with
      | none =>
        simp only [partsL, fromLs, dmOf, stepOf, StepFacts]
        intro v hv; have := mdl [] (by simp [partsL, fromLs]) v hv; exact this.symm
      | some a' =>
        obtain ⟨pa, -⟩ := after_part l r gx gr a' ha
        cases ea : (normC a').isEmpty
        · have e : fromLs (partsL none (some a')) = [normC a'] := by simp [partsL, fromLs, ea]
          rw [e]
          exact part_facts (.range l) r l rfl a' pa ea (fun v hv => by
            have := mdl _ e v hv; simpa [dmOf, allowsD] using this)
        · have e : fromLs (partsL none (some a')) = [] := by simp [partsL, fromLs, ea]
          rw [e]; simp only [dmOf, stepOf, StepFacts]
          intro v hv; have := mdl _ e v hv; exact this.symm
    | some b' =>
      obtain ⟨pb, below⟩ := before_part l r gx gr s b' hb
      cases a with
      | none =>
        cases eb : (normC b').isEmpty
        · have e : fromLs (partsL (some b') none) = [normC b'] := by simp [partsL, fromLs, eb]
          rw [e]
          exact part_facts (.range l) r l rfl b' pb eb (fun v hv => by
            have := mdl _ e v hv; simpa [dmOf, allowsD] using this)
        · have e : fromLs (partsL (some b') none) = [] := by simp [partsL, fromLs, eb]
          rw [e]; simp only [dmOf, stepOf, StepFacts]
          intro v hv; have := mdl _ e v hv; exact this.symm
      | some a' =>
        obtain ⟨pa, ah⟩ := after_part l r gx gr a' ha
        cases eb : (normC b').isEmpty <;> cases ea : (normC a').isEmpty
        · have e : fromLs (partsL (some b') (some a')) = [normC b', normC a'] := by
            simp [partsL, fromLs, eb, ea]
          rw [e]
          simp only [dmOf, stepOf, StepFacts]
          have nb := norm_part pb eb
          have na := norm_part pa ea
          refine ⟨part_pieceG nb, part_pieceG na, fun v hv hf => ?_, ah, na.hi, fun v hv => ?_⟩
          · rw [allows_normC b' pb.acc v hv] at hf; exact below v hf
          · have := mdl _ e v hv; simpa [dmOf, allowsD] using this
        · have e : fromLs (partsL (some b') (some a')) = [normC b'] := by simp [partsL, fromLs, eb, ea]
          rw [e]
          exact part_facts (.range l) r l rfl b' pb eb (fun v hv => by
            have := mdl _ e v hv; simpa [dmOf, allowsD] using this)
        · have e : fromLs (partsL (some b') (some a')) = [normC a'] := by simp [partsL, fromLs, eb, ea]
          rw [e]
          exact part_facts (.range l) r l rfl a' pa ea (fun v hv => by
            have := mdl _ e v hv; simpa [dmOf, allowsD] using this)
        · have e : fromLs (partsL (some b') (some a')) = [] := by simp [partsL, fromLs, eb, ea]
          rw [e]; simp only [dmOf, stepOf, StepFacts]
          intro v hv; have := mdl _ e v hv; exact this.symm
  | empty => simp [isPiece] at px
  | any => simp [isPiece] at px

/-- The left list of `do_difference/3`: a head, below every piece of the
ordered rest. -/
def LOK : List CM → Prop
  | [] => True
  | x :: T => PieceG x ∧ (∀ v, VOK v → highOK (toR x).hi (toR x).ih v = true → anyC T v = false) ∧
      SortedR (T.map toR) ∧ ∀ y ∈ T, PieceG y

theorem allowsL_toR (T : List CM) (h : ∀ y ∈ T, PieceG y) (v : VS) : allowsL (T.map toR) v = anyC T v := by
  simp only [allowsL, anyC, List.any_map]
  exact any_congr_mem T _ _ (fun y hy => allows_toR' y (h y hy).1 v)

theorem lok_tail (x : CM) (T : List CM) (h : LOK (x :: T)) : LOK T := by
  obtain ⟨-, -, sorted, pieces⟩ := h
  match T, sorted, pieces with
  | [], _, _ => trivial
  | y :: T', sorted, pieces =>
    refine ⟨pieces y List.mem_cons_self, fun v _ hv => ?_, sorted_tail sorted,
      fun z hz => pieces z (List.mem_cons_of_mem _ hz)⟩
    have := chain_below (toR y) (T'.map toR) sorted (fun s hs => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
      exact (pieces z (List.mem_cons_of_mem _ hz)).2.2) v hv
    rwa [allowsL_toR T' (fun z hz => pieces z (List.mem_cons_of_mem _ hz))] at this

theorem allowsC_range (r : RM) (v : VS) : allowsC (.range r) v = allowsR r v := rfl

theorem anyC_cons (c : CM) (cs : List CM) (v : VS) : anyC (c :: cs) v = (allowsC c v || anyC cs v) := by
  simp [anyC]

theorem anyC_append (a b : List CM) (v : VS) : anyC (a ++ b) v = (anyC a v || anyC b v) := by
  simp [anyC, List.any_append]

theorem do_difference_spec : ∀ (k : Nat) (L : List CM) (R : List RM) (acc : List CM), L.length + R.length ≤ k →
    LOK L → (∀ r ∈ R, okR r) → SortedR R → (∀ c ∈ acc, AccOK c) →
    ∀ n, ∃ g : GM, Elixir.HexSolver.Constraint.«do_difference/3» (DT (n + k + 3)) (Term.list (L.map CM.term))
        (Term.list (R.map RM.term)) (Term.list (acc.map CM.term)) = .ok g.term ∧
      ∀ v, VOK v → allowsG g v = (anyC acc v || (anyC L v && !allowsL R v))
  | k, L, [], acc, _, hL, _, _, ok, n => by
    have okall : ∀ c ∈ acc.reverse ++ L, AccOK c := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ok c (List.mem_reverse.mp hc)
      · match L, hL, hc with
        | [], _, hc => simp at hc
        | x :: T, ⟨px, _, _, pT⟩, hc =>
          rcases List.mem_cons.mp hc with rfl | hc
          · exact px.2.1
          · exact (pT c hc).2.1
    refine ⟨fromL (acc.reverse ++ L), do_difference_right_nil _ _ (ofTable_inner _ _) (n + k + 1) rfl L acc okall,
      fun v hv => by simp [allows_fromL _ okall v hv, anyC_append, anyC_reverse, allowsL]⟩
  | k, [], r :: R, acc, _, _, _, _, ok, n =>
    ⟨fromL acc.reverse, do_difference_left_nil _ _ (ofTable_inner _ _) (n + k + 1) rfl r R acc ok,
      fun v hv => by
        simp [allows_fromL _ (fun c hc => ok c (List.mem_reverse.mp hc)) v hv, anyC]⟩
  | 0, x :: T, r :: R, _, hk, _, _, _, _, _ => by simp at hk
  | k + 1, x :: T, r :: R, acc, hk, hL, gR, sR, ok, n => by
    simp only [List.length_cons] at hk
    have hx := hL.1
    have gx := pieceG_good hx
    have gr := gR r List.mem_cons_self
    have gR' : ∀ s ∈ R, okR s := fun s hs => gR s (List.mem_cons_of_mem _ hs)
    have vR' : ∀ s ∈ R, validR s = true := fun s hs => (gR' s hs).1
    have hT := lok_tail x T hL
    have below := hL.2.1
    -- A version in `r` is in no later range.
    have rest : ∀ v, highOK r.hi r.ih v = true → allowsL R v = false := chain_below r R sR vR'
    rw [do_difference_step (DT (n + (k + 1) + 3)) (DT (n + k + 3)) (ofTable_inner _ _) (n + k + 1) rfl
      x hx.1 hx.2.1 r gr.2 T R acc]
    have facts := step_facts x r hx gr
    generalize dstep x r = st at facts ⊢
    cases st with
    | dropR =>
      obtain ⟨g, hg, ag⟩ := do_difference_spec k (x :: T) R acc (by simp; omega) hL gR' (sorted_tail sR) ok n
      refine ⟨g, hg, fun v hv => ?_⟩
      have gap : (allowsR r v && (allowsC x v || anyC T v)) = false := by
        cases hr : allowsR r v
        · rfl
        · have hi : highOK r.hi r.ih v = true := by simp [allowsR] at hr; exact hr.2
          have lo := disjoint r (toR x) v facts
          simp only [hi, Bool.true_and] at lo
          have xh := below_high (toR x) v gx.1 lo
          rw [← allows_toR' x hx.1 v, allowsR, lo, below v hv xh]
          rfl
      rw [ag v hv, anyC_cons, allowsL_cons]
      revert gap
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;> simp
    | pushL =>
      obtain ⟨g, hg, ag⟩ := do_difference_spec k T (r :: R) (x :: acc) (by simp; omega) hT gR sR
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc <;> first | exact hx.2.1 | exact ok c hc) n
      refine ⟨g, hg, fun v hv => ?_⟩
      have gap : (allowsC x v && (allowsR r v || allowsL R v)) = false := by
        cases hxv : allowsC x v
        · rfl
        · rw [← allows_toR' x hx.1 v] at hxv
          have hi : highOK (toR x).hi (toR x).ih v = true := by simp [allowsR] at hxv; exact hxv.2
          have lo := disjoint (toR x) r v facts
          simp only [hi, Bool.true_and] at lo
          have rh := below_high r v gr.1 lo
          simp [allowsR, lo, rest v rh]
      rw [ag v hv, anyC_cons, anyC_cons, allowsL_cons]
      revert gap
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;> simp
    | split f l =>
      obtain ⟨pf, pl, fbelow, ah, hil, model⟩ := facts
      have hL' : LOK (l :: T) := ⟨pl, fun v hv h => below v hv (hil v hv h), hL.2.2.1, hL.2.2.2⟩
      obtain ⟨g, hg, ag⟩ := do_difference_spec k (l :: T) R (f :: acc) (by simp; omega) hL' gR' (sorted_tail sR)
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc <;> first | exact pf.2.1 | exact ok c hc) n
      refine ⟨g, hg, fun v hv => ?_⟩
      have g1 : (allowsC f v && allowsL R v) = false := by
        cases hf : allowsC f v
        · rfl
        · simp [rest v (below_high r v gr.1 (fbelow v hv hf))]
      have g2 : (allowsR r v && anyC T v) = false := by
        cases hr : allowsR r v
        · rfl
        · have hi : highOK r.hi r.ih v = true := by simp [allowsR] at hr; exact hr.2
          simp [below v hv (ahigher_true (toR x) r v ah hi)]
      have m := model v hv
      rw [ag v hv, anyC_cons, anyC_cons, anyC_cons, allowsL_cons]
      revert g1 g2 m
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;>
        cases allowsC f v <;> cases allowsC l v <;> simp
    | keep c =>
      obtain ⟨pc, hic, ah, model⟩ := facts
      have hL' : LOK (.range c :: T) := ⟨pc, fun v hv h => below v hv (hic v hv h), hL.2.2.1, hL.2.2.2⟩
      obtain ⟨g, hg, ag⟩ := do_difference_spec k (.range c :: T) R acc (by simp; omega) hL' gR' (sorted_tail sR) ok n
      refine ⟨g, hg, fun v hv => ?_⟩
      have g2 : (allowsR r v && anyC T v) = false := by
        cases hr : allowsR r v
        · rfl
        · have hi : highOK r.hi r.ih v = true := by simp [allowsR] at hr; exact hr.2
          simp [below v hv (hic v hv (ahigher_true c r v ah hi))]
      have m := model v hv
      rw [ag v hv, anyC_cons, anyC_cons, allowsL_cons, allowsC_range]
      revert g2 m
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;>
        cases allowsR c v <;> simp
    | push c =>
      obtain ⟨pc, ah, model⟩ := facts
      obtain ⟨g, hg, ag⟩ := do_difference_spec k T (r :: R) (.range c :: acc) (by simp; omega) hT gR sR
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy <;> first | exact pc.2.1 | exact ok y hy) n
      refine ⟨g, hg, fun v hv => ?_⟩
      have g1 : (allowsR c v && allowsL R v) = false := by
        cases hc : allowsR c v
        · rfl
        · have hi : highOK c.hi c.ih v = true := by simp [allowsR] at hc; exact hc.2
          simp [rest v (ahigher_false c r v ah hi)]
      have m := model v hv
      rw [ag v hv, anyC_cons, anyC_cons, allowsL_cons, allowsC_range]
      revert g1 m
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;>
        cases allowsR c v <;> simp
    | drop =>
      obtain ⟨g, hg, ag⟩ := do_difference_spec k T (r :: R) acc (by simp; omega) hT gR sR ok n
      refine ⟨g, hg, fun v hv => ?_⟩
      have m := facts v hv
      rw [ag v hv, anyC_cons, allowsL_cons]
      revert m
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;> simp

/-! ### A range minus a union -/

/-- The reduction of `difference/2` on a range and a union: the current part,
which is empty once a part is covered, and the parts below it. -/
def rwRun : List CM → CM → List CM → CM × List CM
  | [], x, acc => (x, acc)
  | u :: us, x, acc =>
    if slowerC u x then rwRun us x acc
    else if slowerC x u then (x, acc)
    else match diffP x u with
      | .two f l => rwRun us l (f :: acc)
      | .one .empty => (.empty, acc)
      | .one c => rwRun us c acc

/-- The accumulator of the reduction as a term. -/
@[reducible] def rwTerm (st : CM × List CM) : Term :=
  .tuple #[st.1.term, Term.list (st.2.map CM.term)]

/-- The constraint `difference/2` builds from the reduction. -/
def rwFinal : CM × List CM → GM
  | (.empty, acc) => fromL acc.reverse
  | (x, []) => .one x
  | (x, acc) => .union (x :: acc).reverse

/-- One step of the reduction. -/
def rwStep (u x : CM) (acc : List CM) : Term :=
  if slowerC u x then .tuple #[.atom "cont", rwTerm (x, acc)]
  else if slowerC x u then .tuple #[.atom "halt", rwTerm (x, acc)]
  else match diffP x u with
    | .two f l => .tuple #[.atom "cont", rwTerm (l, f :: acc)]
    | .one .empty => .tuple #[.atom "halt", rwTerm (.empty, acc)]
    | .one c => .tuple #[.atom "cont", rwTerm (c, acc)]

theorem piece_cases {c : CM} (h : isPiece c = true) : (∃ x, c = .ver x) ∨ (∃ r, c = .range r) := by
  cases c <;> simp [isPiece] at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem dmOf_acc (cs : List CM) (h : ∀ c ∈ cs, AccOK c) :
    (∀ f l, dmOf (fromLs cs) = .two f l → AccOK f ∧ AccOK l) ∧
      (∀ c, dmOf (fromLs cs) = .one c → c ≠ .empty → AccOK c) := by
  have canon := fromLs_canon cs h
  generalize fromLs cs = ps at canon
  match ps with
  | [] => exact ⟨fun f l e => (by simp [dmOf] at e), fun c e ne => (by simp [dmOf] at e; exact absurd e.symm ne)⟩
  | [x] =>
    refine ⟨fun f l e => (by simp [dmOf] at e), fun c e _ => ?_⟩
    simp only [dmOf, DM.one.injEq] at e
    subst e
    exact canonP_acc (canon _ (by simp))
  | a :: b :: _ =>
    refine ⟨fun f l e => ?_, fun c e => (by simp [dmOf] at e)⟩
    simp only [dmOf, DM.two.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨canonP_acc (canon _ (by simp)), canonP_acc (canon _ (by simp))⟩

theorem diffP_acc (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (au : AccOK u) :
    (∀ f l, diffP x u = .two f l → AccOK f ∧ AccOK l) ∧ (∀ c, diffP x u = .one c → c ≠ .empty → AccOK c) := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu <;> dsimp only [diffP]
  · refine ⟨fun f l e => (by split at e <;> cases e), fun c e ne => ?_⟩
    split at e <;> cases e
    · exact absurd rfl ne
    · exact ax
  · refine ⟨fun f l e => (by split at e <;> cases e), fun c e ne => ?_⟩
    split at e <;> cases e
    · exact absurd rfl ne
    · exact ax
  · rename_i l y
    unfold diffV
    split
    · split
      · exact ⟨fun f l e => (by cases e), fun c e ne => (by cases e; exact absurd rfl ne)⟩
      · split
        · refine ⟨fun f l e => (by cases e), fun c e ne => ?_⟩
          cases e
          rcases normR_acc { l with il := false } ax with h | h
          · exact absurd h ne
          · exact h
        · split
          · refine ⟨fun f l e => (by cases e), fun c e ne => ?_⟩
            cases e
            rcases normR_acc { l with ih := false } ax with h | h
            · exact absurd h ne
            · exact h
          · apply dmOf_acc
            intro c hc
            simp at hc
            rcases hc with rfl | rfl
            · exact ⟨ax.1, au⟩
            · exact ⟨au, ax.2⟩
    · exact ⟨fun f l e => (by cases e), fun c e _ => (by cases e; exact ax)⟩
  · rename_i l r
    obtain ⟨d, hd⟩ := diff_some l r
    simp only [hd, Option.getD_some]
    unfold diffR at hd
    split at hd
    · obtain ⟨b, hb⟩ := before_some l r
      obtain ⟨a, ha⟩ := after_some l r
      simp only [hb, ha, Option.some.injEq] at hd
      subst hd
      exact dmOf_acc _ (parts_ok l r ax au b a hb ha)
    · simp only [Option.some.injEq] at hd
      subst hd
      exact ⟨fun f l e => (by cases e), fun c e _ => (by cases e; exact ax)⟩

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem diff_fun_code (n : Nat) (u x : CM) (hu : isPiece u = true) (hx : isPiece x = true) (au : AccOK u)
    (ax : AccOK x) (acc : List CM) :
    Constraint.«-difference/2-fun-1-/2» (DT (n + 2)) u.term (.tuple #[x.term, Term.list (acc.map CM.term)]) =
      .ok (rwStep u x acc) := by
  have sl1 := slowerC_code u x (piece_cases hu) (piece_cases hx)
  have sl2 := slowerC_code x u (piece_cases hx) (piece_cases hu)
  have dc := diff_piece_code n x u hx hu ax au
  have shape := diffP_shape x u hx hu ax au
  rw [Constraint.«-difference/2-fun-1-/2».eq_def]
  simp only [sl1, Constraints.Range.«strictly_higher?/2», sl2, rwStep]
  cases h1 : slowerC u x
  · cases h2 : slowerC x u
    · simp only [Erlang.erlang.«/=/2», boolT, bind, Except.bind, dc]
      simp
      generalize diffP x u = d at shape
      rcases d with c | ⟨a, b⟩
      · cases c with
        | empty => simp [Term.getMapKeys]
        | any => simp [shapeD] at shape
        | ver w => simp [Term.getMapKeys]
        | range c => simp [Term.getMapKeys]
      · simp [Term.getMapKeys]
    · simp [Erlang.erlang.«/=/2»]
  · simp [Erlang.erlang.«/=/2»]

theorem diff_fun (n : Nat) (u st : Term) :
    (DT (n + 1)).pure (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-1-" 2 #[]) #[u, st] =
      Elixir.HexSolver.Constraint.«-difference/2-fun-1-/2» (DT n) u st := by
  rfl

theorem rw_piece (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (au : AccOK u) :
    (∀ f l, diffP x u = .two f l → isPiece l = true ∧ AccOK f ∧ AccOK l) ∧
      (∀ c, diffP x u = .one c → c ≠ .empty → isPiece c = true ∧ AccOK c) := by
  have shape := diffP_shape x u hx hu ax au
  obtain ⟨a2, a1⟩ := diffP_acc x u hx hu ax au
  constructor
  · intro f l h
    have := a2 f l h
    rw [h] at shape; simp [shapeD] at shape; exact ⟨shape.2, this⟩
  · intro c h ne
    have := a1 c h ne
    rw [h] at shape; cases c <;> simp_all [shapeD, isPiece]

theorem list_reduce_code (n : Nat) : ∀ (ps : List CM) (x : CM) (acc : List CM),
    (∀ p ∈ ps, isPiece p = true ∧ AccOK p) → isPiece x = true → AccOK x →
    ∃ tag, Elixir.Enumerable.List.«reduce/3» (DT (n + 3)) (Term.list (ps.map CM.term))
      (.tuple #[.atom "cont", rwTerm (x, acc)])
      (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-1-" 2 #[]) =
        .ok (.tuple #[tag, rwTerm (rwRun ps x acc)])
  | [], x, acc, _, _, _ => ⟨.atom "done", by simp [Elixir.Enumerable.List.«reduce/3», rwRun]⟩
  | u :: us, x, acc, hps, hx, ax => by
    have hu := hps u List.mem_cons_self
    have hus : ∀ p ∈ us, isPiece p = true ∧ AccOK p := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    obtain ⟨tl, tc⟩ := rw_piece x u hx hu.1 ax hu.2
    rw [Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [List.map_cons]
    rw [diff_fun, diff_fun_code n u x hu.1 hx hu.2 ax acc]
    simp only [bind, Except.bind, rwStep, rwRun]
    by_cases h1 : slowerC u x = true
    · simp only [h1, ite_true]
      exact list_reduce_code n us x acc hus hx ax
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : slowerC x u = true
      · simp only [h2, ite_true]
        exact ⟨.atom "halted", by simp [Elixir.Enumerable.List.«reduce/3»]⟩
      · simp only [h2, Bool.false_eq_true, ite_false]
        generalize hd : diffP x u = d at tl tc
        rcases d with c | ⟨f, l⟩
        · by_cases e : c = .empty
          · subst e
            exact ⟨.atom "halted", by simp [Elixir.Enumerable.List.«reduce/3»]⟩
          · have := list_reduce_code n us c acc hus (tc c rfl e).1 (tc c rfl e).2
            cases c <;> simp_all
        · exact list_reduce_code n us l (f :: acc) hus (tl f l rfl).1 (tl f l rfl).2.2

theorem impl_for_list (l : List Term) :
    Elixir.Enumerable.«impl_for!/1» (Term.list l) = .ok (.atom "Elixir.Enumerable.List") := by
  cases l <;> simp [Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1»]

theorem reduce_while_code (n : Nat) (ps : List CM) (x : CM) (hps : ∀ p ∈ ps, isPiece p = true ∧ AccOK p)
    (hx : isPiece x = true) (ax : AccOK x) :
    Elixir.Enum.«reduce_while/3» (DT (n + 3)) (Term.list (ps.map CM.term)) (rwTerm (x, []))
      (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-1-" 2 #[]) =
        .ok (rwTerm (rwRun ps x [])) := by
  obtain ⟨tag, h⟩ := list_reduce_code n ps x [] hps hx ax
  simp [Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», impl_for_list, h,
    Erlang.erlang.«element/2»]

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem diff_range_union_code (D D' : Dispatcher) (hD : D.inner = some D') (n : Nat) (hn : D' = DT (n + 1))
    (l : RM)
    (ps : List CM) (x : CM) (acc : List CM) (ok : ∀ c ∈ acc, AccOK c)
    (h : Elixir.Enum.«reduce_while/3» D' (Term.list (ps.map CM.term)) (.tuple #[l.term, .nil])
      (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-1-" 2 #[]) = .ok (rwTerm (x, acc))) :
    Constraint.«difference/2» D l.term (unionL ps) = .ok (rwFinal (x, acc)).term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps
  simp [h]
  cases x with
  | empty =>
    have fl := from_list_gm_code n acc.reverse (fun c hc => ok c (List.mem_reverse.mp hc))
    rw [List.map_reverse, ← hn] at fl
    simp [reverse_list, fl, rwFinal]
  | ver w =>
    match acc with
    | [] => simp [rwFinal]
    | a :: rest =>
      have := reverse_list D' ((CM.ver w :: a :: rest).map CM.term)
      simp only [List.map_cons] at this
      simp [this, rwFinal]
  | range r =>
    match acc with
    | [] => simp [rwFinal]
    | a :: rest =>
      have := reverse_list D' ((CM.range r :: a :: rest).map CM.term)
      simp only [List.map_cons] at this
      simp [this, rwFinal]
  | any =>
    match acc with
    | [] => simp [rwFinal]
    | a :: rest =>
      have := reverse_list D' ((CM.any :: a :: rest).map CM.term)
      simp only [List.map_cons] at this
      simp [this, rwFinal]

theorem slowerC_disjoint (p q : CM) (hp : isPiece p = true) (hq : isPiece q = true) (h : slowerC p q = true)
    (v : VS) : (allowsC p v && allowsC q v) = false := by
  have d := disjoint (toR p) (toR q) v (slowerC_toR' p q hp hq h)
  rw [← allows_toR' p hp, ← allows_toR' q hq]
  simp only [allowsR]
  revert d
  cases lowOK (toR p).lo (toR p).il v <;> cases highOK (toR p).hi (toR p).ih v <;>
    cases lowOK (toR q).lo (toR q).il v <;> cases highOK (toR q).hi (toR q).ih v <;> simp

/-- A version lower than the minimum of `w`, a valid range, is in no range of
an ordered list starting with `w`. -/
theorem below_list (w : RM) (rest : List RM) (h : SortedR (w :: rest)) (valid : ∀ s ∈ w :: rest, validR s = true)
    (v : VS) (lo : lowOK w.lo w.il v = false) : allowsL (w :: rest) v = false := by
  rw [allowsL_cons]
  have hi := below_high w v (valid w List.mem_cons_self) lo
  simp [allowsR, lo, chain_below w rest h (fun s hs => valid s (List.mem_cons_of_mem _ hs)) v hi]

theorem diffR_two (l r : RM) (f a : CM) (h : diffR l r = some (.two f a)) :
    ∃ b' a', beforeR l r = some (some b') ∧ afterR l r = some (some a') ∧ f = normC b' ∧ a = normC a' := by
  unfold diffR at h
  split at h
  · obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a', ha⟩ := after_some l r
    simp only [hb, ha, Option.some.injEq] at h
    cases b with
    | none =>
      cases a' with
      | none => simp [joinD, partsL, fromLs, dmOf] at h
      | some a'' => cases ea : (normC a'').isEmpty <;> simp [joinD, partsL, fromLs, dmOf, ea] at h
    | some b' =>
      cases a' with
      | none => cases eb : (normC b').isEmpty <;> simp [joinD, partsL, fromLs, dmOf, eb] at h
      | some a'' =>
        cases eb : (normC b').isEmpty <;> cases ea : (normC a'').isEmpty <;>
          simp [joinD, partsL, fromLs, dmOf, eb, ea] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨b', a'', hb, ha, rfl, rfl⟩
  · simp at h

theorem two_first_below (x u f l : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (au : AccOK u)
    (h : diffP x u = .two f l) (v : VS) (hv : VOK v) (hf : allowsC f v = true) :
    lowOK (toR u).lo (toR u).il v = false := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu
  · simp only [diffP] at h; split at h <;> simp at h
  · simp only [diffP] at h; split at h <;> simp at h
  · rename_i lr y
    simp only [diffP, diffV] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · cases eb : (normC (.range { lr with hi := some y, ih := false })).isEmpty <;>
              cases ea : (normC (.range { lr with lo := some y, il := false })).isEmpty <;>
              simp [fromLs, dmOf, eb, ea] at h
            obtain ⟨rfl, -⟩ := h
            rw [allows_normC (.range { lr with hi := some y, ih := false }) ⟨ax.1, au⟩ v hv] at hf
            simp only [allowsC, allowsR, Bool.and_eq_true] at hf
            have hv' := hf.2
            simp only [toR, pointR]
            hs_keys [y.key, v.key]
            revert hv'
            simp only [highOK, lowOK]
            hs_rank
            intro hv'
            hs_omega
    · simp at h
  · rename_i lr r
    obtain ⟨d, hd⟩ := diff_some lr r
    simp only [diffP, hd, Option.getD_some] at h
    subst h
    obtain ⟨b', a', hb, -, rfl, -⟩ := diffR_two lr r f l hd
    rw [allows_normC b' (before_acc lr r ax au b' hb) v hv] at hf
    have := before_allows lr r v (some b') hb
    simp only [optC, hf] at this
    simp only [toR]
    cases e : lowOK r.lo r.il v
    · rfl
    · rw [e] at this; simp at this

theorem pieceOK_isPiece {c : CM} (h : PieceOK c) : isPiece c = true := by
  cases c <;> first | rfl | exact h.elim

theorem anyC_toR (us : List CM) (oks : ∀ u ∈ us, PieceOK u) (v : VS) : allowsL (us.map toR) v = anyC us v := by
  simp only [allowsL, anyC, List.any_map]
  exact any_congr_mem us _ _ (fun c hc => allows_toR c (oks c hc) v)

/-- A version at or below the maximum of `u`, the first piece of an ordered
union, and not in `u` is in no piece of the union. -/
theorem union_below (u : CM) (us : List CM) (oks : ∀ p ∈ u :: us, PieceOK p) (chain : ChainA (u :: us)) (v : VS)
    (lo : lowOK (toR u).lo (toR u).il v = false) : anyC (u :: us) v = false := by
  have sorted := sorted_toR (u :: us) oks chain
  have := below_list (toR u) (us.map toR) sorted (fun s hs => by
    have hs' : s ∈ (u :: us).map toR := by simpa using hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs'
    exact (ok_toR c (oks c hc)).1) v lo
  rw [← List.map_cons, anyC_toR (u :: us) oks] at this
  exact this

theorem chain_tail {u : CM} {us : List CM} (h : ChainA (u :: us)) : ChainA us := by
  cases us with
  | nil => trivial
  | cons => exact h.2

theorem normR_canonP (r : RM) (hr : r.ok) : normR r = .empty ∨ CanonP (normR r) := by
  cases e : normR r with
  | empty => exact .inl rfl
  | ver x => exact .inr (normR_ver_ok r hr x e)
  | range y => exact .inr (canon_normR r hr y e)
  | any => exact absurd e (normR_ne_any r)

theorem dmOf_canon (cs : List CM) (h : ∀ c ∈ cs, AccOK c) :
    (∀ f l, dmOf (fromLs cs) = .two f l → CanonP f ∧ CanonP l) ∧
      (∀ c, dmOf (fromLs cs) = .one c → c ≠ .empty → CanonP c) := by
  have canon := fromLs_canon cs h
  generalize fromLs cs = ps at canon
  match ps with
  | [] => exact ⟨fun f l e => (by simp [dmOf] at e), fun c e ne => (by simp [dmOf] at e; exact absurd e.symm ne)⟩
  | [x] =>
    refine ⟨fun f l e => (by simp [dmOf] at e), fun c e _ => ?_⟩
    simp only [dmOf, DM.one.injEq] at e
    subst e
    exact canon _ (by simp)
  | a :: b :: _ =>
    refine ⟨fun f l e => ?_, fun c e => (by simp [dmOf] at e)⟩
    simp only [dmOf, DM.two.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨canon _ (by simp), canon _ (by simp)⟩

theorem diffP_canon (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (au : AccOK u) :
    (∀ f l, diffP x u = .two f l → CanonP f ∧ CanonP l) ∧
      (∀ c, diffP x u = .one c → c ≠ .empty → c = x ∨ CanonP c) := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu <;> dsimp only [diffP]
  · refine ⟨fun f l e => (by split at e <;> cases e), fun c e ne => ?_⟩
    split at e <;> cases e
    · exact absurd rfl ne
    · exact .inl rfl
  · refine ⟨fun f l e => (by split at e <;> cases e), fun c e ne => ?_⟩
    split at e <;> cases e
    · exact absurd rfl ne
    · exact .inl rfl
  · rename_i l y
    unfold diffV
    split
    · split
      · exact ⟨fun f l e => (by cases e), fun c e ne => (by cases e; exact absurd rfl ne)⟩
      · split
        · refine ⟨fun f l e => (by cases e), fun c e ne => ?_⟩
          cases e
          rcases normR_canonP { l with il := false } ax with h | h
          · exact absurd h ne
          · exact .inr h
        · split
          · refine ⟨fun f l e => (by cases e), fun c e ne => ?_⟩
            cases e
            rcases normR_canonP { l with ih := false } ax with h | h
            · exact absurd h ne
            · exact .inr h
          · have := dmOf_canon [.range { l with hi := some y, ih := false }, .range { l with lo := some y, il := false }]
              (by
                intro c hc
                simp at hc
                rcases hc with rfl | rfl
                · exact ⟨ax.1, au⟩
                · exact ⟨au, ax.2⟩)
            exact ⟨this.1, fun c e ne => .inr (this.2 c e ne)⟩
    · exact ⟨fun f l e => (by cases e), fun c e _ => (by cases e; exact .inl rfl)⟩
  · rename_i l r
    obtain ⟨d, hd⟩ := diff_some l r
    simp only [hd, Option.getD_some]
    unfold diffR at hd
    split at hd
    · obtain ⟨b, hb⟩ := before_some l r
      obtain ⟨a, ha⟩ := after_some l r
      simp only [hb, ha, Option.some.injEq] at hd
      subst hd
      have := dmOf_canon _ (parts_ok l r ax au b a hb ha)
      exact ⟨this.1, fun c e ne => .inr (this.2 c e ne)⟩
    · simp only [Option.some.injEq] at hd
      subst hd
      exact ⟨fun f l e => (by cases e), fun c e _ => (by cases e; exact .inl rfl)⟩

theorem canonP_pieceG {c : CM} (h : CanonP c) : PieceG c := ⟨canonP_isPiece h, canonP_acc h, canonP_validR h⟩

/-- The parts `difference/2` makes of a piece are pieces. -/
theorem diffP_parts (x u : CM) (hx : PieceG x) (hu : isPiece u = true) (au : AccOK u) :
    (∀ f l, diffP x u = .two f l → PieceG f ∧ PieceG l) ∧
      (∀ c, diffP x u = .one c → c ≠ .empty → PieceG c) := by
  obtain ⟨c2, c1⟩ := diffP_canon x u hx.1 hu hx.2.1 au
  refine ⟨fun f l e => ⟨canonP_pieceG (c2 f l e).1, canonP_pieceG (c2 f l e).2⟩, fun c e ne => ?_⟩
  rcases c1 c e ne with rfl | h
  · exact hx
  · exact canonP_pieceG h

theorem rw_sem : ∀ (us : List CM) (x : CM) (acc : List CM), (∀ u ∈ us, PieceOK u) → ChainA us →
    PieceG x → (∀ c ∈ acc, AccOK c) →
    (∀ c ∈ (rwRun us x acc).2, AccOK c) ∧
      ∀ v, VOK v → anyC ((rwRun us x acc).1 :: (rwRun us x acc).2) v = (anyC acc v || (allowsC x v && !anyC us v))
  | [], x, acc, _, _, _, ok => by
    refine ⟨ok, fun v _ => ?_⟩
    simp [rwRun, anyC, Bool.or_comm]
  | u :: us, x, acc, oks, chain, hx, ok => by
    have ou := oks u List.mem_cons_self
    have hu := pieceOK_isPiece ou
    have oks' : ∀ p ∈ us, PieceOK p := fun p hp => oks p (List.mem_cons_of_mem _ hp)
    have chain' := chain_tail chain
    by_cases h1 : slowerC u x = true
    · simp only [rwRun, h1, ite_true]
      obtain ⟨iok, ihs⟩ := rw_sem us x acc oks' chain' hx ok
      refine ⟨iok, fun v hv => ?_⟩
      rw [ihs v hv, anyC_cons]
      have d := slowerC_disjoint u x hu hx.1 h1 v
      revert d
      cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;> simp
    simp only [rwRun, h1, Bool.false_eq_true, ite_false]
    by_cases h2 : slowerC x u = true
    · simp only [h2, ite_true]
      refine ⟨ok, fun v hv => ?_⟩
      have gap' : (allowsC x v && anyC (u :: us) v) = false := by
        cases hxv : allowsC x v
        · rfl
        · rw [← allows_toR' x hx.1 v] at hxv
          have hi : highOK (toR x).hi (toR x).ih v = true := by simp [allowsR] at hxv; exact hxv.2
          have lo := disjoint (toR x) (toR u) v (slowerC_toR' x u hx.1 hu h2)
          simp only [hi, Bool.true_and] at lo
          simp [union_below u us oks chain v lo]
      rw [anyC_cons, anyC_cons]
      rw [anyC_cons] at gap'
      revert gap'
      cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;> simp
    simp only [h2, Bool.false_eq_true, ite_false]
    have au : AccOK u := by
      cases u with
      | ver w => exact ou
      | range r => exact ou.1.2
      | _ => exact ou.elim
    have model := diffP_model x u hx.1 hu hx.2.1 au
    have parts := diffP_parts x u hx hu au
    generalize hd : diffP x u = d at model parts
    rcases d with c | ⟨f, l⟩
    · by_cases e : c = .empty
      · subst e
        refine ⟨ok, fun v hv => ?_⟩
        have m : (allowsC x v && !allowsC u v) = false := (model v hv).symm
        have e : allowsC .empty v = false := rfl
        rw [anyC_cons, anyC_cons, e, Bool.false_or]
        revert m
        cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;> simp
      · have pc := parts.2 c rfl e
        split
        · rename_i heq; simp at heq
        · rename_i heq; simp only [DM.one.injEq] at heq; exact absurd heq e
        rename_i c' _ heq
        simp only [DM.one.injEq] at heq
        subst heq
        obtain ⟨iok, ihs⟩ := rw_sem us c acc oks' chain' pc ok
        refine ⟨iok, fun v hv => ?_⟩
        rw [ihs v hv, anyC_cons]
        have := model v hv
        simp only [allowsD] at this
        rw [this]
        cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;> simp
    · obtain ⟨pf, pl⟩ := parts.1 f l rfl
      obtain ⟨iok, ihs⟩ := rw_sem us l (f :: acc) oks' chain' pl
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact pf.2.1; exact ok c hc)
      refine ⟨iok, fun v hv => ?_⟩
      rw [ihs v hv, anyC_cons, anyC_cons]
      have m := model v hv
      simp only [allowsD] at m
      have fb : (allowsC f v && anyC us v) = false := by
        cases hf : allowsC f v
        · rfl
        · have lo := two_first_below x u f l hx.1 hu hx.2.1 au hd v hv hf
          have := union_below u us oks chain v lo
          rw [anyC_cons] at this
          simp only [Bool.or_eq_false_iff] at this
          simp [this.2]
      revert m fb
      cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;>
        cases allowsC f v <;> cases allowsC l v <;> simp

theorem rw_acc (l : RM) (gl : goodR l) (ps : List CM) (oks : ∀ u ∈ ps, PieceOK u) (chain : ChainA ps) :
    ∀ c ∈ (rwRun ps (.range l) []).2, AccOK c :=
  (rw_sem ps (.range l) [] oks chain ⟨rfl, gl.2, gl.valid⟩ (by simp)).1

theorem allows_rwFinal (l : RM) (gl : goodR l) (ps : List CM) (oks : ∀ u ∈ ps, PieceOK u) (chain : ChainA ps)
    (v : VS) (hv : VOK v) : allowsG (rwFinal (rwRun ps (.range l) [])) v = (allowsR l v && !anyC ps v) := by
  have hs := (rw_sem ps (.range l) [] oks chain ⟨rfl, gl.2, gl.valid⟩ (by simp)).2 v hv
  have racc := rw_acc l gl ps oks chain
  generalize rwRun ps (.range l) [] = st at hs racc
  obtain ⟨x, acc⟩ := st
  have e0 : anyC [] v = false := rfl
  rw [e0, Bool.false_or, allowsC_range] at hs
  rw [← hs]
  cases x with
  | empty =>
    simp only [rwFinal]
    rw [allows_fromL _ (fun c hc => racc c (List.mem_reverse.mp hc)) v hv,
      anyC_reverse, anyC_cons]
    rfl
  | _ =>
    cases acc with
    | nil => simp only [rwFinal, allowsG]; rw [anyC_cons, e0, Bool.or_false]
    | cons a rest => simp only [rwFinal, allowsG]; rw [anyC_reverse]

/-! ### The clauses of `difference/2` -/

open Elixir.HexSolver in
theorem diff_empty_code (D D' : Dispatcher) (hD : D.inner = some D') (t : Term) :
    Constraint.«difference/2» D CM.empty.term t = .ok CM.empty.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps

open Elixir.HexSolver in
theorem diff_range_empty_code (D D' : Dispatcher) (hD : D.inner = some D') (l : RM) :
    Constraint.«difference/2» D l.term CM.empty.term = .ok l.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps
  simp

open Elixir.HexSolver in
theorem diff_union_code (D D' : Dispatcher) (hD : D.inner = some D') (ps : List CM) (t : Term) :
    Constraint.«difference/2» D (unionL ps) t =
      (do
        let a ← Constraint.«to_ranges/1» D' (unionL ps)
        let b ← Constraint.«to_ranges/1» D' t
        Constraint.«do_difference/3» D' a b .nil) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps
  simp

/-! ### `difference/2` -/

/-- A result of `difference/2` on two pieces as a constraint. -/
def dmG : DM → GM
  | .one c => .one c
  | .two a b => .union [a, b]

theorem dmG_term (d : DM) : (dmG d).term = d.term := by
  cases d <;> rfl

theorem allows_dmG (d : DM) (v : VS) : allowsG (dmG d) v = allowsD d v := by
  cases d <;> simp [dmG, allowsG, allowsD, anyC]

theorem pieceG_range (r : RM) (g : okR r) : PieceG (.range r) := ⟨rfl, g.2, g.1⟩

theorem toR_range_map (rs : List RM) : (rs.map CM.range).map toR = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, ih]; rfl

theorem term_range_map (rs : List RM) : (rs.map CM.range).map CM.term = rs.map RM.term := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, ih]

theorem anyC_range_map (rs : List RM) (v : VS) : anyC (rs.map CM.range) v = allowsL rs v := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons, anyC_cons, ih, allowsL_cons]; rfl

theorem lok_ranges (rs : List RM) (good : ∀ r ∈ rs, okR r) (sorted : SortedR rs) : LOK (rs.map CM.range) := by
  match rs, good, sorted with
  | [], _, _ => trivial
  | r :: rest, good, sorted =>
    refine ⟨pieceG_range r (good r List.mem_cons_self), fun v _ hv => ?_, ?_, ?_⟩
    · rw [anyC_range_map]
      exact chain_below r rest sorted (fun s hs => (good s (List.mem_cons_of_mem _ hs)).1) v hv
    · rw [toR_range_map]; exact sorted_tail sorted
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      exact pieceG_range s (good s (List.mem_cons_of_mem _ hs))

open Elixir.HexSolver in
theorem difference_union_gm (ps : List CM) (hp : UnionOK ps) (b : GM) (hb : ValidG b) (n : Nat) :
    ∃ g : GM, Constraint.«difference/2» (DT (n + (ps.length + (toRs b).length) + 4)) (unionL ps) b.term =
      .ok g.term ∧ ∀ v, VOK v → allowsG g v = (anyC ps v && !allowsG b v) := by
  obtain ⟨gp, sp, ap⟩ := toRs_good (.union ps) hp
  obtain ⟨gb, sb, ab⟩ := toRs_good b hb
  have k : ((ps.map toR).map CM.range).length + (toRs b).length ≤ ps.length + (toRs b).length := by simp
  obtain ⟨g, hg, ag⟩ := do_difference_spec _ _ (toRs b) [] k (lok_ranges _ gp sp) gb sb (by simp) n
  refine ⟨g, ?_, fun v hv => ?_⟩
  · rw [diff_union_code _ _ (ofTable_inner _ _), to_ranges_code _ (.union ps) hp, to_ranges_code _ b hb]
    rw [term_range_map] at hg
    exact hg
  · rw [ag v hv, ab, anyC_range_map]
    have := ap v
    simp only [toRs] at this
    simp [anyC, this, allowsG]

/-- A version minus a constraint. -/
theorem allows_version_minus (g : GM) (x v : VS) :
    allowsG (if allowsG g x then .one .empty else .one (.ver x)) v = ((vc x v == .eq) && !allowsG g v) := by
  by_cases e : vc x v = .eq
  · rw [← allowsG_congr g x v e]
    cases allowsG g x <;> simp [allowsG, allowsC, e]
  · have f : (vc x v == .eq) = false := by simpa using e
    cases allowsG g x <;> simp [allowsG, allowsC, f]

open Elixir.HexSolver in
/-- `difference/2` on two constraints, from some call depth on. -/
theorem difference_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«difference/2» (DT (n + K)) a.term b.term = .ok g.term ∧
      ∀ v, VOK v → allowsG g v = (allowsG a v && !allowsG b v) := by
  match a, ha, b, hb with
  | .one .empty, _, b, _ =>
    exact ⟨1, fun n => ⟨.one .empty, diff_empty_code _ _ (ofTable_inner _ _) _, fun v _ => rfl⟩⟩
  | .one (.ver x), _, b, _ =>
    refine ⟨2, fun n => ⟨if allowsG b x then .one .empty else .one (.ver x), ?_,
      fun v _ => allows_version_minus b x v⟩⟩
    rw [diff_ver_code (DT (n + 2)) (DT (n + 1)) (ofTable_inner _ _) x b.term (allowsG b x) (allowsG_code n b x)]
    cases allowsG b x <;> rfl
  | .one .any, ha, _, _ => exact ha.elim
  | .one (.range l), _, .one .empty, _ =>
    exact ⟨1, fun n => ⟨.one (.range l), diff_range_empty_code _ _ (ofTable_inner _ _) l,
      fun v _ => by simp [allowsG, allowsC]⟩⟩
  | .one (.range l), gl, .one (.ver y), hy =>
    refine ⟨2, fun n => ⟨dmG (diffP (.range l) (.ver y)), ?_, fun v hv => ?_⟩⟩
    · rw [dmG_term]
      exact diff_piece_code n (.range l) (.ver y) rfl rfl gl.2 hy
    · rw [allows_dmG, diffP_model (.range l) (.ver y) rfl rfl gl.2 hy v hv]
      rfl
  | .one (.range l), gl, .one (.range r), gr =>
    refine ⟨2, fun n => ⟨dmG (diffP (.range l) (.range r)), ?_, fun v hv => ?_⟩⟩
    · rw [dmG_term]
      exact diff_piece_code n (.range l) (.range r) rfl rfl gl.2 gr.2
    · rw [allows_dmG, diffP_model (.range l) (.range r) rfl rfl gl.2 gr.2 v hv]
      rfl
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), gl, .union ps, ⟨_, oks, chain⟩ =>
    refine ⟨4, fun n => ⟨rwFinal (rwRun ps (.range l) []), ?_, fun v hv => ?_⟩⟩
    · exact diff_range_union_code _ _ (ofTable_inner _ _) (n + 2) rfl l ps _ _ (rw_acc l gl ps oks chain)
        (reduce_while_code n ps (.range l)
          (fun u hu => ⟨pieceOK_isPiece (oks u hu), by
            have := oks u hu
            cases u with
            | ver w => exact this
            | range r => exact this.1.2
            | _ => exact this.elim⟩) rfl gl.2)
    · rw [allows_rwFinal l gl ps oks chain v hv]
      rfl
  | .union ps, hp, b, hb =>
    refine ⟨ps.length + (toRs b).length + 4, fun n => ?_⟩
    obtain ⟨g, hg, ag⟩ := difference_union_gm ps hp b hb n
    refine ⟨g, ?_, ag⟩
    rw [show n + (ps.length + (toRs b).length + 4) = n + (ps.length + (toRs b).length) + 4 by omega]
    exact hg

theorem difference_allows_any (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_allows_any:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_allows_any:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «difference_allows_any:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  obtain ⟨K, hK⟩ := difference_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, ag⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «difference_allows_any:ensures/3», ha, hb, hw, bind, Except.bind, hg,
    allowsG_code, ag w wk, not_boolT, andAlso_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

end HexSolverLaws
