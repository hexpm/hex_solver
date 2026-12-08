module

public import Lynx
public import HexSolverLaws.IntersectValid

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.difference/2` returns valid constraints. The parts of a
piece minus another piece lie within the piece, and when there are two, the
first is apart from the second, so each part stays apart from what the piece
was apart from.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-! ### The parts of a piece -/

theorem apart_hiLE (p x : RM) (xv : validR x = true) (h : apartR p x = true) : hiLE p x = true := by
  obtain ⟨plo, phi, pil, pih⟩ := p
  obtain ⟨lo, hi, il, ih⟩ := x
  hs_keys (okeys phi ++ okeys lo ++ okeys hi)
  revert xv h
  cases phi <;> cases lo <;> cases hi <;> cases pih <;> cases il <;> cases ih <;>
    (try simp only [validR, apartR, hiLE]) <;> hs_rank <;> intro xv h <;> hs_omega

theorem apart_trans (p x t : RM) (xv : validR x = true) (h1 : apartR p x = true) (h2 : apartR x t = true) :
    apartR p t = true :=
  apart_mono x t p t h2 (apart_hiLE p x xv h1) (loGE_refl t)

/-- A part within `x`, by the order of the bounds. -/
def Within (c x : RM) : Prop := loGE c x = true ∧ hiLE c x = true

theorem within_refl (x : RM) : Within x x := ⟨loGE_refl x, hiLE_refl x⟩

theorem before_within (l r b : RM) (lv : validR l = true) (s : slower l r = false) (c : CM)
    (h : beforeR l r = some (some c)) (hb : b = toR c) : Within b l := by
  subst hb
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  unfold beforeR at h
  split at h
  · rename_i al
    split at h
    · rename_i q
      cases lo with
      | none => simp at h
      | some a =>
        simp only at h
        split at h
        · rename_i flags
          cases h
          simp only [toR, pointR]
          hs_keys (okeys hi ++ [a.key])
          revert lv
          cases hi <;> cases ih <;> simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags <;>
            obtain ⟨rfl, rfl⟩ := flags <;> (try simp only [Within, validR, loGE, hiLE]) <;> hs_rank <;>
            intro lv <;> hs_omega
        · simp at h
    · cases h
      simp only [toR]
      hs_keys (okeys lo ++ okeys hi ++ okeys lo')
      revert lv s al
      cases lo <;> cases hi <;> cases lo' <;> cases il <;> cases ih <;> cases il' <;>
        (try simp only [Within, validR, slower, alower, loGE, hiLE]) <;> hs_rank <;> intro lv s al <;> hs_omega
  · simp at h

theorem after_within (l r a : RM) (lv : validR l = true) (s : slower r l = false) (c : CM)
    (h : afterR l r = some (some c)) (ha : a = toR c) : Within a l := by
  subst ha
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  unfold afterR at h
  split at h
  · rename_i ah
    split at h
    · rename_i q
      cases hi with
      | none => simp at h
      | some a =>
        simp only at h
        split at h
        · rename_i flags
          cases h
          simp only [toR, pointR]
          hs_keys (okeys lo ++ [a.key])
          revert lv
          cases lo <;> cases il <;> simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags <;>
            obtain ⟨rfl, rfl⟩ := flags <;> (try simp only [Within, validR, loGE, hiLE]) <;> hs_rank <;>
            intro lv <;> hs_omega
        · simp at h
    · cases h
      simp only [toR]
      hs_keys (okeys lo ++ okeys hi ++ okeys hi')
      revert lv s ah
      cases lo <;> cases hi <;> cases hi' <;> cases il <;> cases ih <;> cases ih' <;>
        (try simp only [Within, validR, slower, ahigher, loGE, hiLE]) <;> hs_rank <;> intro lv s ah <;> hs_omega
  · simp at h

/-- The part below a range and the part above it are apart. -/
theorem before_after_apart (l r : RM) (rv : validR r = true) (b a : CM) (hb : beforeR l r = some (some b))
    (ha : afterR l r = some (some a)) : apartR (toR b) (toR a) = true := by
  obtain ⟨y, ly, sb⟩ := before_shape l r b hb
  obtain ⟨z, hz, sa⟩ := after_shape l r a ha
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only at ly hz
  subst ly hz
  rcases sb with ⟨x, rfl, ex, hil⟩ | ⟨rfl, -⟩ <;> rcases sa with ⟨w, rfl, ew, hih⟩ | ⟨rfl, -⟩
  · simp only at hil hih
    subst hil hih
    simp only [toR, pointR]
    hs_keys [x.key, y.key, z.key, w.key]
    revert rv ex ew
    simp only [validR, apartR]
    hs_rank
    intro rv ex ew
    hs_omega
  · simp only at hil
    subst hil
    simp only [toR, pointR]
    hs_keys [x.key, y.key, z.key]
    revert rv ex
    cases ih <;> simp only [validR, apartR, Bool.not_true, Bool.not_false] <;> hs_rank <;> intro rv ex <;> hs_omega
  · simp only at hih
    subst hih
    simp only [toR, pointR]
    hs_keys [y.key, z.key, w.key]
    revert rv ew
    cases il <;> simp only [validR, apartR, Bool.not_true, Bool.not_false] <;> hs_rank <;> intro rv ew <;> hs_omega
  · simp only [toR]
    hs_keys [y.key, z.key]
    revert rv
    cases il <;> cases ih <;> simp only [validR, apartR, Bool.not_true, Bool.not_false] <;> hs_rank <;>
      intro rv <;> hs_omega

theorem minOff_within (l : RM) : Within { l with il := false } l := by
  obtain ⟨lo, hi, il, ih⟩ := l
  refine ⟨?_, hiLE_refl _⟩
  cases lo <;> simp [loGE, vc_refl]

theorem maxOff_within (l : RM) : Within { l with ih := false } l := by
  obtain ⟨lo, hi, il, ih⟩ := l
  refine ⟨loGE_refl _, ?_⟩
  cases hi <;> simp [hiLE, vc_refl]

theorem below_within (l : RM) (y : VS) (a : allowsR l y = true) : Within { l with hi := some y, ih := false } l := by
  obtain ⟨lo, hi, il, ih⟩ := l
  refine ⟨loGE_refl _, ?_⟩
  hs_keys (okeys hi ++ [y.key])
  revert a
  cases lo <;> cases hi <;> cases il <;> cases ih <;> (try simp only [allowsR, lowOK, highOK, hiLE]) <;> hs_rank <;>
    intro a <;> hs_omega

theorem above_within (l : RM) (y : VS) (a : allowsR l y = true) : Within { l with lo := some y, il := false } l := by
  obtain ⟨lo, hi, il, ih⟩ := l
  refine ⟨?_, hiLE_refl _⟩
  hs_keys (okeys lo ++ [y.key])
  revert a
  cases lo <;> cases hi <;> cases il <;> cases ih <;> (try simp only [allowsR, lowOK, highOK, loGE]) <;> hs_rank <;>
    intro a <;> hs_omega

theorem split_apart (l : RM) (y : VS) :
    apartR { l with hi := some y, ih := false } { l with lo := some y, il := false } = true := by
  simp [apartR, vc_refl]

/-- The parts of a piece minus a piece lie within it, and two parts are apart. -/
theorem diffP_within (x u : CM) (hx : PieceG x) (hu : isPiece u = true) (gu : goodR (toR u)) :
    (∀ f l, diffP x u = .two f l → apartR (toR f) (toR l) = true ∧ Within (toR f) (toR x) ∧
      Within (toR l) (toR x)) ∧
    (∀ c, diffP x u = .one c → c ≠ .empty → Within (toR c) (toR x)) := by
  obtain ⟨px, ax, vx⟩ := hx
  cases x <;> simp [isPiece] at px <;> cases u <;> simp [isPiece] at hu
  · rename_i w y
    refine ⟨fun f l h => by simp only [diffP] at h; split at h <;> simp at h, fun c h ne => ?_⟩
    simp only [diffP] at h
    split at h
    · simp only [DM.one.injEq] at h; subst h; exact absurd rfl ne
    · simp only [DM.one.injEq] at h; subst h; exact within_refl _
  · rename_i w r
    refine ⟨fun f l h => by simp only [diffP] at h; split at h <;> simp at h, fun c h ne => ?_⟩
    simp only [diffP] at h
    split at h
    · simp only [DM.one.injEq] at h; subst h; exact absurd rfl ne
    · simp only [DM.one.injEq] at h; subst h; exact within_refl _
  · rename_i l y
    simp only [diffP]
    by_cases a : allowsR l y = true
    · simp only [a, ite_true]
      by_cases s : bothR l y = true
      · simp only [s, ite_true]
        exact ⟨fun f l h => by simp at h, fun c h ne => by simp only [DM.one.injEq] at h; exact absurd h.symm ne⟩
      simp only [s, Bool.false_eq_true, ite_false]
      by_cases m : oeqB l.lo (some y) = true
      · simp only [m, ite_true]
        refine ⟨fun f l h => by simp at h, fun c h _ => ?_⟩
        simp only [DM.one.injEq] at h
        subst h
        exact minOff_within l
      simp only [m, Bool.false_eq_true, ite_false]
      by_cases n : oeqB l.hi (some y) = true
      · simp only [n, ite_true]
        refine ⟨fun f l h => by simp at h, fun c h _ => ?_⟩
        simp only [DM.one.injEq] at h
        subst h
        exact maxOff_within l
      simp only [n, Bool.false_eq_true, ite_false]
      refine ⟨fun f l' h => ?_, fun c h => by simp at h⟩
      simp only [DM.two.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨split_apart l y, below_within l y a, above_within l y a⟩
    · simp only [a, Bool.false_eq_true, ite_false]
      refine ⟨fun f l h => by simp at h, fun c h _ => ?_⟩
      simp only [DM.one.injEq] at h
      subst h
      exact within_refl _
  · rename_i l r
    simp only [diffP]
    by_cases an : anyR l r = true
    · have s1 : slower l r = false := by
        simp only [anyR, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at an; simpa using an.2
      have s2 : slower r l = false := by
        simp only [anyR, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at an; simpa using an.1
      obtain ⟨b, hb⟩ := before_some l r
      obtain ⟨a, ha⟩ := after_some l r
      have hd : diffR l r = some (joinD b a) := by simp [diffR, an, hb, ha]
      simp only [hd, Option.getD_some]
      cases b <;> cases a <;> simp only [joinD]
      · exact ⟨fun f l h => by simp at h, fun c h ne => by simp only [DM.one.injEq] at h; exact absurd h.symm ne⟩
      · rename_i c
        exact ⟨fun f l h => by simp at h, fun c' h _ => by
          simp only [DM.one.injEq] at h; subst h; exact after_within l r _ vx s2 c ha rfl⟩
      · rename_i c
        exact ⟨fun f l h => by simp at h, fun c' h _ => by
          simp only [DM.one.injEq] at h; subst h; exact before_within l r _ vx s1 c hb rfl⟩
      · rename_i c c'
        refine ⟨fun f l' h => ?_, fun c h => by simp at h⟩
        simp only [DM.two.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨before_after_apart l r gu.1 _ _ hb ha, before_within l r _ vx s1 _ hb rfl,
          after_within l r _ vx s2 _ ha rfl⟩
    · have hd : diffR l r = some (.one (.range l)) := by simp [diffR, an]
      simp only [hd, Option.getD_some]
      refine ⟨fun f l h => by simp at h, fun c h _ => ?_⟩
      simp only [DM.one.injEq] at h
      subst h
      exact within_refl _

/-! ### Constraints of parts -/

theorem pieceG_validG (c : CM) (h : PieceG c) : ValidG (.one c) := by
  obtain ⟨p, a, v⟩ := h
  cases c with
  | ver w => exact a
  | range r => exact ⟨v, a⟩
  | empty => exact a.elim
  | any => simp [isPiece] at p

theorem pieceG_pieceOK (c : CM) (h : PieceG c) (b : ((toR c).lo.isSome || (toR c).hi.isSome) = true) : PieceOK c := by
  obtain ⟨p, a, v⟩ := h
  cases c with
  | ver w => exact a
  | range r => exact ⟨⟨v, a⟩, b⟩
  | empty => exact a.elim
  | any => simp [isPiece] at p

theorem pieceG_outP {c : CM} (h : PieceG c) : OutP c := ⟨h.2.1, h.2.2⟩

/-- A union of ordered pieces is valid. -/
theorem union_valid_of (cs : List CM) (hl : 2 ≤ cs.length) (ok : ∀ c ∈ cs, PieceG c) (chain : ChainR (cs.map toR)) :
    ValidO (.union cs) := by
  have b := chain_bounded cs hl chain
  refine .inl ⟨hl, fun c hc => pieceG_pieceOK c (ok c hc) (b c hc), ?_⟩
  exact chainR_chainA cs (fun c hc => (ok c hc).1) chain

/-- `difference/2` on two pieces returns a valid constraint. -/
theorem dm_valid (x u : CM) (hx : PieceG x) (hu : isPiece u = true) (gu : goodR (toR u)) :
    ValidO (dmG (diffP x u)) := by
  obtain ⟨p2, p1⟩ := diffP_parts x u hx hu gu
  obtain ⟨w2, -⟩ := diffP_within x u hx hu gu
  generalize diffP x u = d at *
  cases d with
  | one c =>
    by_cases e : c = .empty
    · subst e; exact .inl trivial
    · exact .inl (pieceG_validG c (p1 c rfl e))
  | two f l =>
    obtain ⟨pf, pl⟩ := p2 f l rfl
    obtain ⟨a, -, -⟩ := w2 f l rfl
    exact union_valid_of [f, l] (by simp) (fun c hc => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact pf
      · exact pl) ⟨a, trivial⟩

/-! ### A range minus a union -/

theorem chain_snoc (acc : List CM) (c : CM) (chain : ChainR (acc.reverse.map toR))
    (h : ∀ p ∈ acc.head?, apartR (toR p) (toR c) = true) : ChainR ((c :: acc).reverse.map toR) := by
  rw [List.reverse_cons, List.map_append]
  refine chainR_append _ _ chain ?_ ?_
  · trivial
  intro x hx y hy
  simp only [List.map_cons, List.map_nil, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hy
  cases acc with
  | nil => simp at hx
  | cons p rest =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
      List.getLast?_singleton, Option.mem_def, Option.some_or, Option.some.injEq] at hx
    subst hx
    exact h p rfl

theorem rw_valid : ∀ (us : List CM) (x : CM) (acc : List CM), (∀ u ∈ us, PieceOK u) → PieceG x →
    (∀ c ∈ acc, PieceG c) → ChainR (acc.reverse.map toR) → (∀ p ∈ acc.head?, apartR (toR p) (toR x) = true) →
    (∀ c ∈ (rwRun us x acc).2, PieceG c) ∧ ChainR ((rwRun us x acc).2.reverse.map toR) ∧
      ((rwRun us x acc).1 = .empty ∨ (PieceG (rwRun us x acc).1 ∧
        ∀ p ∈ (rwRun us x acc).2.head?, apartR (toR p) (toR (rwRun us x acc).1) = true))
  | [], x, acc, _, hx, ok, chain, ab => by
    simp only [rwRun]
    exact ⟨ok, chain, .inr ⟨hx, ab⟩⟩
  | u :: us, x, acc, oks, hx, ok, chain, ab => by
    have ou := oks u List.mem_cons_self
    have hu := pieceOK_isPiece ou
    have gu := good_toR u ou
    have oks' : ∀ p ∈ us, PieceOK p := fun p hp => oks p (List.mem_cons_of_mem _ hp)
    by_cases h1 : slowerC u x = true
    · simp only [rwRun, h1, ite_true]
      exact rw_valid us x acc oks' hx ok chain ab
    simp only [rwRun, h1, Bool.false_eq_true, ite_false]
    by_cases h2 : slowerC x u = true
    · simp only [h2, ite_true]
      exact ⟨ok, chain, .inr ⟨hx, ab⟩⟩
    simp only [h2, Bool.false_eq_true, ite_false]
    obtain ⟨p2, p1⟩ := diffP_parts x u hx hu gu
    obtain ⟨w2, w1⟩ := diffP_within x u hx hu gu
    generalize hd : diffP x u = d at p2 p1 w2 w1
    rcases d with c | ⟨f, l⟩
    · by_cases e : c = .empty
      · subst e
        exact ⟨ok, chain, .inl rfl⟩
      · have pc := p1 c rfl e
        have wc := w1 c rfl e
        split
        · rename_i heq; simp at heq
        · rename_i heq; simp only [DM.one.injEq] at heq; exact absurd heq e
        rename_i c' _ heq
        simp only [DM.one.injEq] at heq
        subst heq
        exact rw_valid us c acc oks' pc ok chain (fun p hp =>
          apart_mono (toR p) (toR x) (toR p) (toR c) (ab p hp) (hiLE_refl _) wc.1)
    · obtain ⟨pf, pl⟩ := p2 f l rfl
      obtain ⟨a, wf, -⟩ := w2 f l rfl
      exact rw_valid us l (f :: acc) oks' pl
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact pf; exact ok c hc)
        (chain_snoc acc f chain (fun p hp =>
          apart_mono (toR p) (toR x) (toR p) (toR f) (ab p hp) (hiLE_refl _) wf.1))
        (fun p hp => by simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp; subst hp; exact a)

theorem rwFinal_valid (l : RM) (gl : goodR l) (ps : List CM) (oks : ∀ u ∈ ps, PieceOK u) :
    ValidO (rwFinal (rwRun ps (.range l) [])) := by
  obtain ⟨ok, chain, last⟩ := rw_valid ps (.range l) [] oks ⟨rfl, ⟨gl.2.1, gl.2.2.1, gl.2.2.2⟩, gl.1⟩ (by simp)
    trivial (by simp)
  generalize rwRun ps (.range l) [] = st at ok chain last
  obtain ⟨x, acc⟩ := st
  simp only at ok chain last
  rcases last with rfl | ⟨px, ab⟩
  · simp only [rwFinal]
    exact fromL_valid _ (fun c hc => pieceG_outP (ok c (List.mem_reverse.mp hc))) chain
  · have all : ∀ c ∈ (x :: acc).reverse, PieceG c := fun c hc => by
      rcases List.mem_cons.mp (List.mem_reverse.mp hc) with rfl | hc
      · exact px
      · exact ok c hc
    have ch := chain_snoc acc x chain ab
    cases x with
    | empty => exact absurd px.2.1 id
    | any => simp [PieceG, isPiece] at px
    | _ =>
      cases acc with
      | nil => exact .inl (pieceG_validG _ px)
      | cons a rest => exact union_valid_of _ (by simp) all ch

/-! ### `do_difference/3` -/

/-- What a step of `do_difference/3` knows about the bounds of its parts. -/
def StepWithin (x : CM) : DStep → Prop
  | .split f l => apartR (toR f) (toR l) = true ∧ Within (toR f) (toR x) ∧ Within (toR l) (toR x)
  | .keep c => Within c (toR x)
  | .push c => Within c (toR x)
  | _ => True

theorem step_within (x : CM) (r : RM) (hx : PieceG x) (gr : goodR r) : StepWithin x (dstep x r) := by
  unfold dstep
  split
  · trivial
  split
  · trivial
  obtain ⟨w2, w1⟩ := diffP_within x (.range r) hx rfl gr
  obtain ⟨-, p1⟩ := diffP_parts x (.range r) hx rfl gr
  generalize diffP x (.range r) = d at w2 w1 p1
  rcases d with c | ⟨f, l⟩
  · by_cases e : c = .empty
    · subst e; trivial
    · rw [stepOf_one c r (p1 c rfl e).1]
      split
      · exact w1 c rfl e
      · exact w1 c rfl e
  · exact w2 f l rfl

theorem do_difference_valid : ∀ (k : Nat) (L : List CM) (R : List RM) (acc : List CM), L.length + R.length ≤ k →
    (∀ y ∈ L, PieceG y) → ChainR (L.map toR) → (∀ r ∈ R, goodR r) → (∀ c ∈ acc, OutP c) →
    ChainR (acc.reverse.map toR) → (∀ p ∈ acc.head?, ∀ x ∈ L.head?, apartR (toR p) (toR x) = true) →
    ∀ n, ∃ g : GM, Elixir.HexSolver.Constraint.«do_difference/3» (DT (n + k + 2)) (Term.list (L.map CM.term))
        (Term.list (R.map RM.term)) (Term.list (acc.map CM.term)) = .ok g.term ∧ ValidO g
  | k, L, [], acc, _, pL, cL, _, ok, chain, ab, n => by
    refine ⟨fromL (acc.reverse ++ L), do_difference_right_nil _ _ (ofTable_inner _ _) _ rfl L acc ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact (ok c (List.mem_reverse.mp hc)).1
      · exact (pL c hc).2.1
    · refine fromL_valid _ (fun c hc => ?_) ?_
      · rcases List.mem_append.mp hc with hc | hc
        · exact ok c (List.mem_reverse.mp hc)
        · exact pieceG_outP (pL c hc)
      · rw [List.map_append]
        refine chainR_append _ _ chain cL ?_
        intro p hp x hx
        cases acc with
        | nil => simp at hp
        | cons q rest =>
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
            List.getLast?_singleton, Option.mem_def, Option.some_or, Option.some.injEq] at hp
          subst hp
          cases L with
          | nil => simp at hx
          | cons y T =>
            simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            subst hx
            exact ab q rfl y rfl
  | k, [], r :: R, acc, _, _, _, _, ok, chain, _, n =>
    ⟨fromL acc.reverse, do_difference_left_nil _ _ (ofTable_inner _ _) _ rfl r R acc (fun c hc => (ok c hc).1),
      fromL_valid _ (fun c hc => ok c (List.mem_reverse.mp hc)) chain⟩
  | 0, x :: T, r :: R, _, hk, _, _, _, _, _, _, _ => by simp at hk
  | k + 1, x :: T, r :: R, acc, hk, pL, cL, gR, ok, chain, ab, n => by
    simp only [List.length_cons] at hk
    have hx := pL x List.mem_cons_self
    have gr := gR r List.mem_cons_self
    have gR' : ∀ s ∈ R, goodR s := fun s hs => gR s (List.mem_cons_of_mem _ hs)
    have pT : ∀ y ∈ T, PieceG y := fun y hy => pL y (List.mem_cons_of_mem _ hy)
    have cT : ChainR (T.map toR) := chainR_tail cL
    have xv : validR (toR x) = true := hx.2.2
    -- The head of `T` is apart from `x`, and from any range within `x`.
    have xt : ∀ c, hiLE c (toR x) = true → ∀ t ∈ T.head?, apartR c (toR t) = true := by
      intro c hc t ht
      cases T with
      | nil => simp at ht
      | cons t' T' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
        subst ht
        exact apart_mono (toR x) (toR t') c (toR t') cL.1 hc (loGE_refl _)
    have px : ∀ c, loGE c (toR x) = true → ∀ p ∈ acc.head?, apartR (toR p) c = true :=
      fun c hc p hp => apart_mono (toR p) (toR x) (toR p) c (ab p hp x rfl) (hiLE_refl _) hc
    rw [do_difference_step (DT (n + (k + 1) + 2)) (DT (n + k + 2)) (DT (n + k + 1))
      (ofTable_inner _ _) (ofTable_inner _ _) x hx.1 r T R acc]
    have facts := step_facts x r hx gr
    have w := step_within x r hx gr
    generalize dstep x r = st at facts w ⊢
    cases st with
    | dropR =>
      exact do_difference_valid k (x :: T) R acc (by simp; omega) pL cL gR' ok chain ab n
    | pushL =>
      exact do_difference_valid k T (r :: R) (x :: acc) (by simp; omega) pT cT gR
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact pieceG_outP hx; exact ok c hc)
        (chain_snoc acc x chain (fun p hp => ab p hp x rfl))
        (fun p hp t ht => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          exact xt (toR x) (hiLE_refl _) t ht) n
    | split f l =>
      obtain ⟨pf, pl, -, -, -, -⟩ := facts
      obtain ⟨a, wf, wl⟩ := w
      exact do_difference_valid k (l :: T) R (f :: acc) (by simp; omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact pl; exact pT y hy)
        (by
          cases T with
          | nil => trivial
          | cons t T' => exact ⟨xt (toR l) wl.2 t rfl, cT⟩)
        gR' (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact pieceG_outP pf; exact ok c hc)
        (chain_snoc acc f chain (px (toR f) wf.1))
        (fun p hp y hy => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp hy
          subst hp hy
          exact a) n
    | keep c =>
      obtain ⟨pc, -, -, -⟩ := facts
      exact do_difference_valid k (.range c :: T) R acc (by simp; omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact pc; exact pT y hy)
        (by
          cases T with
          | nil => trivial
          | cons t T' => exact ⟨xt c w.2 t rfl, cT⟩)
        gR' ok chain
        (fun p hp y hy => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          exact px c w.1 p hp) n
    | push c =>
      obtain ⟨pc, -, -⟩ := facts
      exact do_difference_valid k T (r :: R) (.range c :: acc) (by simp; omega) pT cT gR
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact pieceG_outP pc; exact ok y hy)
        (chain_snoc acc (.range c) chain (px c w.1))
        (fun p hp t ht => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          exact xt c w.2 t ht) n
    | drop =>
      exact do_difference_valid k T (r :: R) acc (by simp; omega) pT cT gR ok chain
        (fun p hp t ht => by
          cases T with
          | nil => simp at ht
          | cons t' T' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
            subst ht
            exact apart_trans (toR p) (toR x) (toR t') xv (ab p hp x rfl) cL.1) n

/-! ### `difference/2` -/

open Elixir.HexSolver in
theorem difference_union_valid (ps : List CM) (hp : UnionOK ps) (b : GM) (hb : ValidG b) (n : Nat) :
    ∃ g : GM, Constraint.«difference/2» (DT (n + (ps.length + (toRs b).length) + 3)) (unionL ps) b.term =
      .ok g.term ∧ ValidO g := by
  obtain ⟨gp, -, -⟩ := toRs_good (.union ps) hp
  obtain ⟨gb, -, -⟩ := toRs_good b hb
  have k : ((ps.map toR).map CM.range).length + (toRs b).length ≤ ps.length + (toRs b).length := by simp
  obtain ⟨g, hg, vg⟩ := do_difference_valid _ _ (toRs b) [] k
    (fun y hy => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy; exact pieceG_range r (gp r hr))
    (by rw [toR_range_map]; exact toRs_chain (.union ps) hp) gb (by simp) trivial (by simp) n
  refine ⟨g, ?_, vg⟩
  rw [diff_union_code _ _ (ofTable_inner _ _), to_ranges_code _ (.union ps) hp, to_ranges_code _ b hb]
  rw [term_range_map] at hg
  exact hg

open Elixir.HexSolver in
/-- `difference/2` on two constraints returns a valid constraint, from some call depth on. -/
theorem difference_valid_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«difference/2» (DT (n + K)) a.term b.term = .ok g.term ∧ ValidO g := by
  match a, ha, b, hb with
  | .one .empty, _, b, _ =>
    exact ⟨1, fun n => ⟨.one .empty, diff_empty_code _ _ (ofTable_inner _ _) _, .inl trivial⟩⟩
  | .one (.ver x), hx, b, _ =>
    refine ⟨2, fun n => ⟨if allowsG b x then .one .empty else .one (.ver x), ?_, ?_⟩⟩
    · rw [diff_ver_code (DT (n + 2)) (DT (n + 1)) (ofTable_inner _ _) x b.term (allowsG b x) (allowsG_code n b x)]
      cases allowsG b x <;> rfl
    · cases allowsG b x
      · exact .inl hx
      · exact .inl trivial
  | .one .any, ha, _, _ => exact ha.elim
  | .one (.range l), hl, .one .empty, _ =>
    exact ⟨1, fun n => ⟨.one (.range l), diff_range_empty_code _ _ (ofTable_inner _ _) l, .inl hl⟩⟩
  | .one (.range l), hl, .one (.ver y), hy =>
    refine ⟨1, fun n => ⟨dmG (diffP (.range l) (.ver y)), ?_, ?_⟩⟩
    · rw [dmG_term]
      exact diff_piece_code _ _ (ofTable_inner _ _) (.range l) (.ver y) rfl rfl
    · exact dm_valid (.range l) (.ver y) (pieceG_range l hl) rfl (good_point y hy)
  | .one (.range l), hl, .one (.range r), hr =>
    refine ⟨1, fun n => ⟨dmG (diffP (.range l) (.range r)), ?_, ?_⟩⟩
    · rw [dmG_term]
      exact diff_piece_code _ _ (ofTable_inner _ _) (.range l) (.range r) rfl rfl
    · exact dm_valid (.range l) (.range r) (pieceG_range l hl) rfl hr
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), hl, .union ps, ⟨_, oks, chain⟩ =>
    refine ⟨3, fun n => ⟨rwFinal (rwRun ps (.range l) []), ?_, rwFinal_valid l hl ps oks⟩⟩
    exact diff_range_union_code _ _ (ofTable_inner _ _) (n + 2) rfl l ps _ _ (rw_acc l hl ps oks chain)
      (reduce_while_code n ps (.range l) (fun u hu => pieceOK_isPiece (oks u hu)) rfl)
  | .union ps, hp, b, hb =>
    refine ⟨ps.length + (toRs b).length + 3, fun n => ?_⟩
    obtain ⟨g, hg, vg⟩ := difference_union_valid ps hp b hb n
    refine ⟨g, ?_, vg⟩
    rw [show n + (ps.length + (toRs b).length + 3) = n + (ps.length + (toRs b).length) + 3 by omega]
    exact hg

theorem difference_valid (left right : Term)
    (requires : «difference_valid:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  simp only [«difference_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K, hK⟩ := difference_valid_gm a b va vb
  refine ⟨K, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  simp only [Lynx.apply_eq, «difference_valid:ensures/2», ha, hb, bind, Except.bind, hg]
  exact valid_ok g vg

end HexSolverLaws
