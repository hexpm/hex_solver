module

public import Lynx
public import HexSolverLaws.IntersectValid

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.difference/2` returns valid constraints. The parts of a
piece minus another piece lie within the piece, and when there are two, the
first is below the piece taken away and the second above it, so a version of
that piece lies between them. Each part keeps the versions between it and the
pieces the piece had them with.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-! ### The parts of a piece -/

theorem two_second_above (x u f l : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x)
    (au : AccOK u) (h : diffP x u = .two f l) (v : VS) (hv : VOK v) (hl : allowsC l v = true) :
    highOK (toR u).hi (toR u).ih v = false := by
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
            obtain ⟨-, rfl⟩ := h
            rw [allows_normC (.range { lr with lo := some y, il := false }) ⟨au, ax.2⟩ v hv] at hl
            simp only [allowsC, allowsR, Bool.and_eq_true] at hl
            have yv := low_lt hl.1
            simp only [toR, pointR, highOK]
            rw [vc_swap, yv]
            rfl
    · simp at h
  · rename_i lr r
    obtain ⟨d, hd⟩ := diff_some lr r
    simp only [diffP, hd, Option.getD_some] at h
    subst h
    obtain ⟨b', a', -, ha, -, rfl⟩ := diffR_two lr r f l hd
    rw [allows_normC a' (after_acc lr r ax au a' ha) v hv] at hl
    have := after_allows lr r v (some a') ha
    simp only [optC, hl] at this
    simp only [toR]
    cases e : highOK r.hi r.ih v
    · rfl
    · rw [e] at this; simp at this

/-- The two parts of a piece minus a piece have a version of that piece between them. -/
theorem two_gap (x u f l : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (au : AccOK u)
    (ne : NonE (toR u)) (cf : CanonP f) (cl : CanonP l) (h : diffP x u = .two f l) : GapR (toR f) (toR l) := by
  obtain ⟨w, hw, aw⟩ := ne
  simp only [allowsR, Bool.and_eq_true] at aw
  refine ⟨w, hw, fun v hv av => ?_, fun v hv av => ?_⟩
  · rw [allows_toR' f (canonP_isPiece cf)] at av
    exact below_low (two_first_below x u f l hx hu ax au h v hv av) aw.1
  · rw [allows_toR' l (canonP_isPiece cl)] at av
    exact above_high aw.2 (two_second_above x u f l hx hu ax au h v hv av)

theorem partC_range {c : CM} (h : PartC c) : PartC (.range (toR c)) := by
  obtain ⟨pc, ac, ne⟩ := h
  refine ⟨rfl, ?_, ne⟩
  cases c with
  | ver w => exact ⟨ac, ac⟩
  | range r => exact ac
  | _ => simp [isPiece] at pc

/-- `difference/2` on two pieces returns a valid constraint. -/
theorem dm_valid (x u : CM) (hx : CanonP x) (hu : CanonP u) : ValidO (dmG (diffP x u)) := by
  obtain ⟨c2, c1⟩ := diffP_canon x u (canonP_isPiece hx) (canonP_isPiece hu) (canonP_acc hx) (canonP_acc hu)
  cases d : diffP x u with
  | one c =>
    by_cases e : c = .empty
    · subst e; exact .inl trivial
    · rcases c1 c d e with rfl | h
      · exact .inl (canonP_validG hx)
      · exact .inl (canonP_validG h)
  | two f l =>
    obtain ⟨cf, cl⟩ := c2 f l d
    exact union_valid_of [f, l] (by simp) (fun c hc => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact cf
      · exact cl)
      ⟨two_gap x u f l (canonP_isPiece hx) (canonP_isPiece hu) (canonP_acc hx) (canonP_acc hu) (canonP_nonE hu)
        cf cl d, trivial⟩

/-- The parts of a piece minus a piece lie within it. -/
theorem diffP_sub (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (au : AccOK u) :
    (∀ f l, diffP x u = .two f l → CanonP f → CanonP l → SubR (toR f) (toR x) ∧ SubR (toR l) (toR x)) ∧
      (∀ c, diffP x u = .one c → isPiece c = true → SubR (toR c) (toR x)) := by
  have m := diffP_model x u hx hu ax au
  refine ⟨fun f l d cf cl => ⟨fun v hv av => ?_, fun v hv av => ?_⟩, fun c d pc v hv av => ?_⟩
  · have := m v hv
    rw [d] at this
    rw [allows_toR' f (canonP_isPiece cf)] at av
    simp only [allowsD, av, Bool.true_or] at this
    rw [allows_toR' x hx]
    exact ((Bool.and_eq_true _ _).mp this.symm).1
  · have := m v hv
    rw [d] at this
    rw [allows_toR' l (canonP_isPiece cl)] at av
    simp only [allowsD, av, Bool.or_true] at this
    rw [allows_toR' x hx]
    exact ((Bool.and_eq_true _ _).mp this.symm).1
  · have := m v hv
    rw [d] at this
    rw [allows_toR' c pc] at av
    simp only [allowsD, av] at this
    rw [allows_toR' x hx]
    exact ((Bool.and_eq_true _ _).mp this.symm).1

/-! ### A range minus a union -/

theorem rw_valid : ∀ (us : List CM) (x : CM) (acc : List CM), (∀ u ∈ us, PieceOK u) → CanonP x →
    (∀ c ∈ acc, CanonP c) → ChainR (acc.reverse.map toR) → (∀ p ∈ acc.head?, GapR (toR p) (toR x)) →
    (∀ c ∈ (rwRun us x acc).2, CanonP c) ∧ ChainR ((rwRun us x acc).2.reverse.map toR) ∧
      ((rwRun us x acc).1 = .empty ∨ (CanonP (rwRun us x acc).1 ∧
        ∀ p ∈ (rwRun us x acc).2.head?, GapR (toR p) (toR (rwRun us x acc).1)))
  | [], x, acc, _, hx, ok, chain, ab => by
    simp only [rwRun]
    exact ⟨ok, chain, .inr ⟨hx, ab⟩⟩
  | u :: us, x, acc, oks, hx, ok, chain, ab => by
    have cu := pieceOK_canonP (oks u List.mem_cons_self)
    have px := canonP_isPiece hx
    have pu := canonP_isPiece cu
    have oks' : ∀ p ∈ us, PieceOK p := fun p hp => oks p (List.mem_cons_of_mem _ hp)
    by_cases h1 : slowerC u x = true
    · simp only [rwRun, h1, ite_true]
      exact rw_valid us x acc oks' hx ok chain ab
    simp only [rwRun, h1, Bool.false_eq_true, ite_false]
    by_cases h2 : slowerC x u = true
    · simp only [h2, ite_true]
      exact ⟨ok, chain, .inr ⟨hx, ab⟩⟩
    simp only [h2, Bool.false_eq_true, ite_false]
    obtain ⟨c2, c1⟩ := diffP_canon x u px pu (canonP_acc hx) (canonP_acc cu)
    obtain ⟨s2, s1⟩ := diffP_sub x u px pu (canonP_acc hx) (canonP_acc cu)
    generalize hd : diffP x u = d at c2 c1 s2 s1
    rcases d with c | ⟨f, l⟩
    · by_cases e : c = .empty
      · subst e
        exact ⟨ok, chain, .inl rfl⟩
      · have cc : CanonP c := by
          rcases c1 c rfl e with rfl | h
          · exact hx
          · exact h
        have sc := s1 c rfl (canonP_isPiece cc)
        split
        · rename_i heq; simp at heq
        · rename_i heq; simp only [DM.one.injEq] at heq; exact absurd heq e
        rename_i c' _ heq
        simp only [DM.one.injEq] at heq
        subst heq
        exact rw_valid us c acc oks' cc ok chain (fun p hp => gap_mono (ab p hp) (fun _ _ h => h) sc)
    · obtain ⟨cf, cl⟩ := c2 f l rfl
      obtain ⟨sf, -⟩ := s2 f l rfl cf cl
      exact rw_valid us l (f :: acc) oks' cl
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact cf; exact ok c hc)
        (chain_snoc acc f chain (fun p hp => gap_mono (ab p hp) (fun _ _ h => h) sf))
        (fun p hp => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          exact two_gap x u f l px pu (canonP_acc hx) (canonP_acc cu) (canonP_nonE cu) cf cl hd)

theorem rwFinal_valid (l : RM) (gl : goodR l) (ps : List CM) (oks : ∀ u ∈ ps, PieceOK u) :
    ValidO (rwFinal (rwRun ps (.range l) [])) := by
  obtain ⟨ok, chain, last⟩ := rw_valid ps (.range l) [] oks gl (by simp) trivial (by simp)
  generalize rwRun ps (.range l) [] = st at ok chain last
  obtain ⟨x, acc⟩ := st
  simp only at ok chain last
  rcases last with rfl | ⟨px, ab⟩
  · simp only [rwFinal]
    exact fromL_valid _ (fun c hc => canonP_partC (ok c (List.mem_reverse.mp hc))) chain
  · have all : ∀ c ∈ (x :: acc).reverse, CanonP c := fun c hc => by
      rcases List.mem_cons.mp (List.mem_reverse.mp hc) with rfl | hc
      · exact px
      · exact ok c hc
    have ch := chain_snoc acc x chain ab
    cases x with
    | empty => exact px.elim
    | any => exact px.elim
    | _ =>
      cases acc with
      | nil => exact .inl (canonP_validG px)
      | cons a rest => exact union_valid_of _ (by simp) all ch

/-! ### `do_difference/3` -/

/-- What a step of `do_difference/3` knows about its parts. -/
def StepPart (x : CM) : DStep → Prop
  | .split f l => CanonP f ∧ CanonP l ∧ GapR (toR f) (toR l) ∧ SubR (toR f) (toR x) ∧ SubR (toR l) (toR x)
  | .keep c => PartC (.range c) ∧ SubR c (toR x)
  | .push c => PartC (.range c) ∧ SubR c (toR x)
  | _ => True

theorem step_part (x : CM) (r : RM) (hx : PartC x) (gr : okR r) (ne : NonE r) : StepPart x (dstep x r) := by
  unfold dstep
  split
  · trivial
  split
  · trivial
  have pr : isPiece (.range r) = true := rfl
  obtain ⟨c2, c1⟩ := diffP_canon x (.range r) hx.1 pr hx.2.1 gr.2
  obtain ⟨s2, s1⟩ := diffP_sub x (.range r) hx.1 pr hx.2.1 gr.2
  generalize hd : diffP x (.range r) = d at c2 c1 s2 s1
  rcases d with c | ⟨f, l⟩
  · by_cases e : c = .empty
    · subst e; trivial
    · have pc : PartC c := by
        rcases c1 c rfl e with rfl | h
        · exact hx
        · exact canonP_partC h
      have sc := s1 c rfl pc.1
      rw [stepOf_one c r pc.1]
      split
      · exact ⟨partC_range pc, sc⟩
      · exact ⟨partC_range pc, sc⟩
  · obtain ⟨cf, cl⟩ := c2 f l rfl
    obtain ⟨sf, sl⟩ := s2 f l rfl cf cl
    exact ⟨cf, cl, two_gap x (.range r) f l hx.1 pr hx.2.1 gr.2 ne cf cl hd, sf, sl⟩

theorem do_difference_valid : ∀ (k : Nat) (L : List CM) (R : List RM) (acc : List CM), L.length + R.length ≤ k →
    (∀ y ∈ L, PartC y) → ChainR (L.map toR) → (∀ r ∈ R, okR r ∧ NonE r) → (∀ c ∈ acc, PartC c) →
    ChainR (acc.reverse.map toR) → (∀ p ∈ acc.head?, ∀ x ∈ L.head?, GapR (toR p) (toR x)) →
    ∀ n, ∃ g : GM, Elixir.HexSolver.Constraint.«do_difference/3» (DT (n + k + 3)) (Term.list (L.map CM.term))
        (Term.list (R.map RM.term)) (Term.list (acc.map CM.term)) = .ok g.term ∧ ValidO g
  | k, L, [], acc, _, pL, cL, _, ok, chain, ab, n => by
    have all : ∀ c ∈ acc.reverse ++ L, PartC c := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ok c (List.mem_reverse.mp hc)
      · exact pL c hc
    refine ⟨fromL (acc.reverse ++ L), do_difference_right_nil _ _ (ofTable_inner _ _) (n + k + 1) rfl L acc
      (fun c hc => (all c hc).2.1), fromL_valid _ all ?_⟩
    rw [List.map_append]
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
    ⟨fromL acc.reverse, do_difference_left_nil _ _ (ofTable_inner _ _) (n + k + 1) rfl r R acc
      (fun c hc => (ok c hc).2.1), fromL_valid _ (fun c hc => ok c (List.mem_reverse.mp hc)) chain⟩
  | 0, x :: T, r :: R, _, hk, _, _, _, _, _, _, _ => by simp at hk
  | k + 1, x :: T, r :: R, acc, hk, pL, cL, gR, ok, chain, ab, n => by
    simp only [List.length_cons] at hk
    have hx := pL x List.mem_cons_self
    have gr := gR r List.mem_cons_self
    have gR' : ∀ s ∈ R, okR s ∧ NonE s := fun s hs => gR s (List.mem_cons_of_mem _ hs)
    have pT : ∀ y ∈ T, PartC y := fun y hy => pL y (List.mem_cons_of_mem _ hy)
    have cT : ChainR (T.map toR) := chainR_tail cL
    -- The head of `T` has a version between it and any part of `x`.
    have xt : ∀ c, SubR c (toR x) → ∀ t ∈ T.head?, GapR c (toR t) := by
      intro c hc t ht
      cases T with
      | nil => simp at ht
      | cons t' T' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
        subst ht
        exact gap_mono cL.1 hc (fun _ _ h => h)
    have px : ∀ c, SubR c (toR x) → ∀ p ∈ acc.head?, GapR (toR p) c :=
      fun c hc p hp => gap_mono (ab p hp x rfl) (fun _ _ h => h) hc
    rw [do_difference_step (DT (n + (k + 1) + 3)) (DT (n + k + 3)) (ofTable_inner _ _) (n + k + 1) rfl
      x hx.1 hx.2.1 r gr.1.2 T R acc]
    have w := step_part x r hx gr.1 gr.2
    generalize dstep x r = st at w ⊢
    cases st with
    | dropR =>
      exact do_difference_valid k (x :: T) R acc (by simp; omega) pL cL gR' ok chain ab n
    | pushL =>
      exact do_difference_valid k T (r :: R) (x :: acc) (by simp; omega) pT cT gR
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact hx; exact ok c hc)
        (chain_snoc acc x chain (fun p hp => ab p hp x rfl))
        (fun p hp t ht => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          exact xt (toR x) (fun _ _ h => h) t ht) n
    | split f l =>
      obtain ⟨cf, cl, a, sf, sl⟩ := w
      exact do_difference_valid k (l :: T) R (f :: acc) (by simp; omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact canonP_partC cl; exact pT y hy)
        (by
          cases T with
          | nil => trivial
          | cons t T' => exact ⟨xt (toR l) sl t rfl, cT⟩)
        gR' (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact canonP_partC cf; exact ok c hc)
        (chain_snoc acc f chain (px (toR f) sf))
        (fun p hp y hy => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp hy
          subst hp hy
          exact a) n
    | keep c =>
      obtain ⟨pc, sc⟩ := w
      exact do_difference_valid k (.range c :: T) R acc (by simp; omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact pc; exact pT y hy)
        (by
          cases T with
          | nil => trivial
          | cons t T' => exact ⟨xt c sc t rfl, cT⟩)
        gR' ok chain
        (fun p hp y hy => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          exact px c sc p hp) n
    | push c =>
      obtain ⟨pc, sc⟩ := w
      exact do_difference_valid k T (r :: R) (.range c :: acc) (by simp; omega) pT cT gR
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact pc; exact ok y hy)
        (chain_snoc acc (.range c) chain (px c sc))
        (fun p hp t ht => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp
          exact xt c sc t ht) n
    | drop =>
      exact do_difference_valid k T (r :: R) acc (by simp; omega) pT cT gR ok chain
        (fun p hp t ht => by
          cases T with
          | nil => simp at ht
          | cons t' T' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
            subst ht
            exact gap_trans (ab p hp x rfl) hx.2.2 cL.1) n

/-! ### `difference/2` -/

open Elixir.HexSolver in
theorem difference_union_valid (ps : List CM) (hp : UnionOK ps) (b : GM) (hb : ValidG b) (n : Nat) :
    ∃ g : GM, Constraint.«difference/2» (DT (n + (ps.length + (toRs b).length) + 4)) (unionL ps) b.term =
      .ok g.term ∧ ValidO g := by
  have k : ((ps.map toR).map CM.range).length + (toRs b).length ≤ ps.length + (toRs b).length := by simp
  obtain ⟨g, hg, vg⟩ := do_difference_valid _ _ (toRs b) [] k
    (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact partC_range (canonP_partC (pieceOK_canonP (hp.2.1 c hc))))
    (by rw [toR_range_map]; exact toRs_chain (.union ps) hp) (toRs_ok b hb) (by simp) trivial (by simp) n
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
    refine ⟨2, fun n => ⟨dmG (diffP (.range l) (.ver y)), ?_, dm_valid (.range l) (.ver y) hl hy⟩⟩
    rw [dmG_term]
    exact diff_piece_code n (.range l) (.ver y) rfl rfl hl.2 hy
  | .one (.range l), hl, .one (.range r), hr =>
    refine ⟨2, fun n => ⟨dmG (diffP (.range l) (.range r)), ?_, dm_valid (.range l) (.range r) hl hr⟩⟩
    rw [dmG_term]
    exact diff_piece_code n (.range l) (.range r) rfl rfl hl.2 hr.2
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), hl, .union ps, ⟨_, oks, chain⟩ =>
    refine ⟨4, fun n => ⟨rwFinal (rwRun ps (.range l) []), ?_, rwFinal_valid l hl ps oks⟩⟩
    exact diff_range_union_code _ _ (ofTable_inner _ _) (n + 2) rfl l ps _ _ (rw_acc l hl ps oks chain)
      (reduce_while_code n ps (.range l)
        (fun u hu => ⟨pieceOK_isPiece (oks u hu), canonP_acc (pieceOK_canonP (oks u hu))⟩) rfl hl.2)
  | .union ps, hp, b, hb =>
    refine ⟨ps.length + (toRs b).length + 4, fun n => ?_⟩
    obtain ⟨g, hg, vg⟩ := difference_union_valid ps hp b hb n
    refine ⟨g, ?_, vg⟩
    rw [show n + (ps.length + (toRs b).length + 4) = n + (ps.length + (toRs b).length) + 4 by omega]
    exact hg

theorem difference_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «difference_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K, hK⟩ := difference_valid_gm a b va vb
  refine ⟨K, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  simp only [Lynx.apply_eq, «difference_valid:ensures/2», ha, hb, bind, Except.bind, hg]
  exact valid_ok _ g vg

end HexSolverLaws
