import Target
import Mathlib

open SimpleGraph

private def ZhanSharp.smallPart (k : ℕ) : Finset (Fin k ⊕ Fin (2 * k + 1)) :=
  Finset.univ.image Sum.inl

private def ZhanSharp.largePart (k : ℕ) : Finset (Fin k ⊕ Fin (2 * k + 1)) :=
  Finset.univ.image Sum.inr

private theorem ZhanSharp.smallPart_card (k : ℕ) : (ZhanSharp.smallPart k).card = k := by
  simp [ZhanSharp.smallPart, Finset.card_image_of_injective _ Sum.inl_injective]

private theorem ZhanSharp.largePart_card (k : ℕ) : (ZhanSharp.largePart k).card = 2 * k + 1 := by
  simp [ZhanSharp.largePart, Finset.card_image_of_injective _ Sum.inr_injective]

private theorem ZhanSharp.connectivity {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (Fin k ⊕ Fin (2 * k + 1))}
    (cross : ∀ a b, G.Adj (.inl a) (.inr b))
    (independent : ∀ b d, ¬ G.Adj (.inr b) (.inr d)) :
    ZhanLongest.IsKConnected G k ∧ ¬ ZhanLongest.IsKConnected G (k + 1) := by
  classical
  constructor
  · refine ⟨by simp, ?_⟩
    intro S hS
    have survivesA : ∃ a : Fin k, (Sum.inl a : Fin k ⊕ Fin (2 * k + 1)) ∉ S := by
      by_contra! all
      have hle := Finset.card_le_card (show ZhanSharp.smallPart k ⊆ S by
        simpa [ZhanSharp.smallPart, Finset.subset_iff] using all)
      rw [ZhanSharp.smallPart_card] at hle
      omega
    have survivesB : ∃ b : Fin (2 * k + 1), (Sum.inr b : Fin k ⊕ Fin (2 * k + 1)) ∉ S := by
      by_contra! all
      have hle := Finset.card_le_card (show ZhanSharp.largePart k ⊆ S by
        simpa [ZhanSharp.largePart, Finset.subset_iff] using all)
      rw [ZhanSharp.largePart_card] at hle
      omega
    obtain ⟨a, ha⟩ := survivesA
    obtain ⟨b, hb⟩ := survivesB
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨.inl a, ha⟩, ?_⟩
    rintro ⟨c | d, h⟩
    · exact (show (G.induce ((↑S : Set _)ᶜ)).Adj ⟨.inl a, ha⟩ ⟨.inr b, hb⟩
          from cross a b).reachable.trans
        (show (G.induce ((↑S : Set _)ᶜ)).Adj ⟨.inr b, hb⟩ ⟨.inl c, h⟩
          from (cross c b).symm).reachable
    · exact (show (G.induce ((↑S : Set _)ᶜ)).Adj ⟨.inl a, ha⟩ ⟨.inr d, h⟩
          from cross a d).reachable
  · intro h
    let A := ZhanSharp.smallPart k
    have hc := h.2 A (by dsimp [A]; rw [ZhanSharp.smallPart_card]; omega)
    have hb : G.induce ((↑A : Set _)ᶜ) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      cases u with
      | inl a => exact (hu (by simp [A, ZhanSharp.smallPart])).elim
      | inr b =>
        cases v with
        | inl c => exact (hv (by simp [A, ZhanSharp.smallPart])).elim
        | inr d => exact iff_of_false (independent b d) (by simp)
    rw [hb] at hc
    have hsub := (connected_bot_iff.mp hc).1
    let x : ↥((↑A : Set (Fin k ⊕ Fin (2 * k + 1)))ᶜ) := ⟨.inr ⟨0, by omega⟩, by simp [A, ZhanSharp.smallPart]⟩
    let y : ↥((↑A : Set (Fin k ⊕ Fin (2 * k + 1)))ᶜ) := ⟨.inr ⟨1, by omega⟩, by simp [A, ZhanSharp.smallPart]⟩
    have he := congrArg (fun z => z.val) (hsub.elim x y)
    have hn : (0 : Fin (2 * k + 1)) ≠ ⟨1, by omega⟩ := by
      intro hxy
      have hv := congrArg Fin.val hxy
      change (0 : ℕ) = 1 at hv
      omega
    exact hn (Sum.inr.inj he)

private def ZhanSharp.isSmall {A B : Type} : A ⊕ B → Bool
  | .inl _ => true
  | .inr _ => false

private def ZhanSharp.isLarge {A B : Type} (v : A ⊕ B) : ℕ :=
  if ZhanSharp.isSmall v then 0 else 1

private theorem ZhanSharp.walk_bound {A B : Type} {G : SimpleGraph (A ⊕ B)}
    (hG : ∀ u v, G.Adj u v → ZhanSharp.isSmall u = true ∨ ZhanSharp.isSmall v = true)
    {u v : A ⊕ B} (P : G.Walk u v) :
    P.support.length + 1 ≤ 2 * P.support.countP ZhanSharp.isSmall +
      ZhanSharp.isLarge u + ZhanSharp.isLarge v := by
  induction P with
  | @nil a => cases a <;> simp [ZhanSharp.isSmall, ZhanSharp.isLarge]
  | @cons u w v h P ih =>
    have hparts := hG u w h
    simp only [Walk.support_cons, List.length_cons, List.countP_cons]
    cases u <;> cases w <;> simp [ZhanSharp.isSmall, ZhanSharp.isLarge] at ih hparts ⊢ <;> omega

private theorem ZhanSharp.mem_smallPart {k : ℕ} (v : Fin k ⊕ Fin (2*k+1)) :
    v ∈ ZhanSharp.smallPart k ↔ ZhanSharp.isSmall v = true := by
  cases v <;> simp [ZhanSharp.smallPart, ZhanSharp.isSmall]

private theorem ZhanSharp.support_card_of_nodup {k : ℕ} (xs : List (Fin k ⊕ Fin (2*k+1)))
    (h : xs.Nodup) :
    (xs.toFinset ∩ ZhanSharp.smallPart k).card = xs.countP ZhanSharp.isSmall := by
  have he : xs.toFinset ∩ ZhanSharp.smallPart k =
      xs.toFinset.filter (fun u => ZhanSharp.isSmall u = true) := by
    ext u
    simp [ZhanSharp.mem_smallPart]
  rw [he, h.card_eq_countP]
  simp

private theorem ZhanSharp.adj_small {k : ℕ} {G : SimpleGraph (Fin k ⊕ Fin (2*k+1))}
    (independent : ∀ b d, ¬ G.Adj (.inr b) (.inr d)) (u v) (h : G.Adj u v) :
    ZhanSharp.isSmall u = true ∨ ZhanSharp.isSmall v = true := by
  cases u <;> cases v <;> simp [ZhanSharp.isSmall] at *
  exact (independent _ _ h).elim

private theorem ZhanSharp.path_bound {k : ℕ} {G : SimpleGraph (Fin k ⊕ Fin (2*k+1))}
    (independent : ∀ b d, ¬ G.Adj (.inr b) (.inr d)) {u v} (P : G.Walk u v)
    (hP : P.IsPath) :
    P.length ≤ 2 * (P.support.toFinset ∩ ZhanSharp.smallPart k).card := by
  rw [ZhanSharp.support_card_of_nodup _ hP.support_nodup]
  have h := ZhanSharp.walk_bound (ZhanSharp.adj_small independent) P
  have hlarge (x : Fin k ⊕ Fin (2*k+1)) : ZhanSharp.isLarge x ≤ 1 := by
    cases x <;> simp [ZhanSharp.isSmall, ZhanSharp.isLarge]
  have := hlarge u
  have := hlarge v
  rw [Walk.length_support] at h
  omega

private theorem ZhanSharp.cycle_bound {k : ℕ} {G : SimpleGraph (Fin k ⊕ Fin (2*k+1))}
    (independent : ∀ b d, ¬ G.Adj (.inr b) (.inr d)) {v} (C : G.Walk v v)
    (hC : C.IsCycle) :
    C.length ≤ 2 * (C.support.toFinset ∩ ZhanSharp.smallPart k).card := by
  have htailNodup := hC.support_nodup
  have hs : C.support.tail.toFinset = C.support.toFinset := by
    ext u
    simp only [List.mem_toFinset]
    constructor
    · exact List.mem_of_mem_tail
    · intro hu
      rw [← C.cons_tail_support] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [← C.support_tail_of_not_nil hC.not_nil]
        exact C.tail.end_mem_support
      · exact hu
  rw [← hs, ZhanSharp.support_card_of_nodup _ htailNodup]
  have h := ZhanSharp.walk_bound (ZhanSharp.adj_small independent) C
  let xs := C.support.tail
  have he : C.support = v :: xs := C.cons_tail_support.symm
  have hh : (v :: xs).length + 1 ≤
      2 * (v :: xs).countP ZhanSharp.isSmall + ZhanSharp.isLarge v + ZhanSharp.isLarge v :=
    he ▸ h
  have hlen : C.length = xs.length := by
    have hr := Walk.length_support C
    rw [he, List.length_cons] at hr
    omega
  rw [hlen]
  change xs.length ≤ 2 * xs.countP ZhanSharp.isSmall
  cases v <;> simp only [List.length_cons, List.countP_cons, ZhanSharp.isSmall,
    ZhanSharp.isLarge, Bool.false_eq_true, ite_false, ite_true] at hh <;> omega

private theorem ZhanSharp.path_from_word {V : Type} {G : SimpleGraph V} {n : ℕ}
    (hn : 0 < n) (vertices : Fin n → V) (hinj : Function.Injective vertices)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Adj (vertices ⟨i, by omega⟩) (vertices ⟨i+1, hi⟩)) :
    ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ P.length + 1 = n ∧
      P.support = List.ofFn vertices := by
  let l := List.ofFn vertices
  have hl : l ≠ [] := by
    intro he
    have hlen := congrArg List.length he
    simp [l] at hlen
    omega
  let P := Walk.ofSupport l hl (List.isChain_ofFn.mpr hchain)
  have hs : P.support = l := Walk.support_ofSupport _ _
  refine ⟨_, _, P, Walk.IsPath.mk' (by rw [hs]; exact List.nodup_ofFn_ofInjective hinj), ?_, hs⟩
  rw [← Walk.length_support, hs, List.length_ofFn]

private theorem ZhanSharp.cycle_from_word {V : Type} {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (vertices : Fin n → V) (hinj : Function.Injective vertices)
    (hchain : ∀ (i : ℕ) (hi : i + 1 < n),
      G.Adj (vertices ⟨i, by omega⟩) (vertices ⟨i+1, hi⟩))
    (hclose : G.Adj (vertices ⟨n-1, by omega⟩) (vertices ⟨0, by omega⟩)) :
    ∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ C.length = n ∧
      C.support = List.ofFn vertices ++ [vertices ⟨0, by omega⟩] := by
  let first := vertices ⟨0, by omega⟩
  let l := List.ofFn vertices
  have hl : l ≠ [] := by
    intro he
    have hlen := congrArg List.length he
    simp [l] at hlen
    omega
  let w := l ++ [first]
  have hw : w ≠ [] := by simp [w]
  have hhead : w.head hw = first := by
    rw [show w.head hw = l.head hl by simp [w, List.head_append_of_ne_nil hl]]
    rw [List.head_eq_getElem_zero]
    simp [l, first]
  have hlast : w.getLast hw = first := by simp [w]
  have hc : w.IsChain G.Adj := by
    unfold w
    apply List.IsChain.append
    · exact List.isChain_ofFn.mpr hchain
    · simp
    · intro u hu v hv
      have hv' : v = first := by simpa [eq_comm] using hv
      have hu' : u = vertices ⟨n-1, by omega⟩ := by
        have he : l.getLast? = some (vertices ⟨n-1, by omega⟩) := by
          rw [List.getLast?_eq_getElem?]
          simp [l, show n-1 < n by omega]
        rw [he] at hu
        simpa [eq_comm] using hu
      simpa [hu', hv', first] using hclose
  let C := (Walk.ofSupport w hw hc).copy hhead hlast
  have hs : C.support = w := by simp [C]
  have hlen : C.length = n := by
    have h := Walk.length_support C
    rw [hs] at h
    simpa [w, l] using h.symm
  have hdrop : C.dropLast.IsPath := by
    apply Walk.IsPath.mk'
    rw [Walk.support_dropLast (by rw [Walk.not_nil_iff_lt_length, hlen]; omega), hs]
    simpa [w, l] using List.nodup_ofFn_ofInjective hinj
  exact ⟨_, C, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hdrop, hlen.symm ▸ hn⟩, hlen, hs⟩

private def ZhanSharp.pathVertex {k : ℕ} (i : Fin (2*k+1)) : Fin k ⊕ Fin (2*k+1) :=
  if h : i.val % 2 = 0 then .inr ⟨i.val / 2, by omega⟩
  else .inl ⟨i.val / 2, by have := i.isLt; omega⟩

private def ZhanSharp.cycleVertex {k : ℕ} (i : Fin (2*k)) : Fin k ⊕ Fin (2*k+1) :=
  if i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
  else .inr ⟨k + 1 + i.val / 2, by omega⟩

private theorem ZhanSharp.pathVertex_injective (k : ℕ) :
    Function.Injective (@ZhanSharp.pathVertex k) := by
  intro i j he
  apply Fin.ext
  unfold ZhanSharp.pathVertex at he
  split at he <;> split at he <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.mk.injEq] at he <;> omega

private theorem ZhanSharp.cycleVertex_injective (k : ℕ) :
    Function.Injective (@ZhanSharp.cycleVertex k) := by
  intro i j he
  apply Fin.ext
  unfold ZhanSharp.cycleVertex at he
  split at he <;> split at he <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.mk.injEq] at he <;> omega

private theorem ZhanSharp.path_adjacency {k : ℕ} {G : SimpleGraph (Fin k ⊕ Fin (2*k+1))}
    (cross : ∀ a b, G.Adj (.inl a) (.inr b)) (i : ℕ) (hi : i+1 < 2*k+1) :
    G.Adj (ZhanSharp.pathVertex ⟨i, by omega⟩) (ZhanSharp.pathVertex ⟨i+1, hi⟩) := by
  by_cases h : i % 2 = 0
  · have hs : (i+1) % 2 ≠ 0 := by omega
    rw [ZhanSharp.pathVertex, ZhanSharp.pathVertex, dite_eq_left h, dite_eq_right hs]
    exact (cross _ _).symm
  · have hs : (i+1) % 2 = 0 := by omega
    rw [ZhanSharp.pathVertex, ZhanSharp.pathVertex, dite_eq_right h, dite_eq_left hs]
    exact cross _ _

private theorem ZhanSharp.cycle_adjacency {k : ℕ} {G : SimpleGraph (Fin k ⊕ Fin (2*k+1))}
    (cross : ∀ a b, G.Adj (.inl a) (.inr b)) (i : ℕ) (hi : i+1 < 2*k) :
    G.Adj (ZhanSharp.cycleVertex ⟨i, by omega⟩) (ZhanSharp.cycleVertex ⟨i+1, hi⟩) := by
  unfold ZhanSharp.cycleVertex
  split <;> split
  · simp only at *; omega
  · exact cross _ _
  · exact (cross _ _).symm
  · simp only at *; omega

private theorem ZhanSharp.cycle_close {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (Fin k ⊕ Fin (2*k+1))}
    (cross : ∀ a b, G.Adj (.inl a) (.inr b)) :
    G.Adj (ZhanSharp.cycleVertex ⟨2*k-1, by omega⟩)
      (ZhanSharp.cycleVertex ⟨0, by omega⟩) := by
  have hodd : (2*k-1) % 2 ≠ 0 := by omega
  simp only [ZhanSharp.cycleVertex, hodd, ite_false, Nat.zero_mod, ite_true]
  exact (cross _ _).symm

private theorem ZhanSharp.shared_vertices {k : ℕ} (hk : 2 ≤ k) :
    (List.ofFn (@ZhanSharp.pathVertex k)).toFinset ∩
      (List.ofFn (@ZhanSharp.cycleVertex k) ++
        [ZhanSharp.cycleVertex ⟨0, by omega⟩]).toFinset =
      ZhanSharp.smallPart k := by
  have hc0 : ZhanSharp.cycleVertex (k := k) ⟨0, by omega⟩ =
      Sum.inl ⟨0, by omega⟩ := by simp [ZhanSharp.cycleVertex]
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append, List.mem_singleton,
    List.mem_ofFn, hc0]
  cases x with
  | inl a =>
    constructor
    · intro _
      simp [ZhanSharp.smallPart]
    · intro _
      have heven : (2 * a.val) % 2 = 0 := by omega
      have hdiv₁ : (2 * a.val + 1) / 2 = a.val := by omega
      have hdiv₀ : (2 * a.val) / 2 = a.val := by omega
      exact ⟨⟨⟨2*a.val+1, by omega⟩, by simp [ZhanSharp.pathVertex, hdiv₁]⟩,
        Or.inl ⟨⟨2*a.val, by omega⟩, by simp [ZhanSharp.cycleVertex, heven, hdiv₀]⟩⟩
  | inr b =>
    simp only [ZhanSharp.smallPart, Finset.mem_image, Sum.inr_ne_inl, Sum.inl_ne_inr,
      or_false, Finset.mem_univ, true_and, exists_false, iff_false]
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    unfold ZhanSharp.pathVertex at hi
    unfold ZhanSharp.cycleVertex at hj
    split at hi <;> split at hj <;> simp only [Sum.inl_ne_inr, Sum.inr.injEq] at hi hj
    have e₁ := congrArg Fin.val hi
    have e₂ := congrArg Fin.val hj
    change i.val / 2 = b.val at e₁
    change k + 1 + j.val / 2 = b.val at e₂
    have := i.isLt
    omega

private theorem ZhanSharp.witnesses {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (Fin k ⊕ Fin (2*k+1))}
    (cross : ∀ a b, G.Adj (.inl a) (.inr b)) :
    ∃ (a b v : Fin k ⊕ Fin (2*k+1)) (P : G.Walk a b) (C : G.Walk v v),
      P.IsPath ∧ C.IsCycle ∧ P.length = 2*k ∧ C.length = 2*k ∧
      P.support.toFinset ∩ C.support.toFinset = ZhanSharp.smallPart k := by
  obtain ⟨a,b,P,hP,lp,sp⟩ :=
    ZhanSharp.path_from_word (by omega) (@ZhanSharp.pathVertex k)
      (ZhanSharp.pathVertex_injective k) (ZhanSharp.path_adjacency cross)
  obtain ⟨v,C,hC,lc,sc⟩ :=
    ZhanSharp.cycle_from_word (by omega) (@ZhanSharp.cycleVertex k)
      (ZhanSharp.cycleVertex_injective k) (ZhanSharp.cycle_adjacency cross)
      (ZhanSharp.cycle_close hk cross)
  refine ⟨a,b,v,P,C,hP,hC,by omega,lc,?_⟩
  rw [sp, sc]
  exact ZhanSharp.shared_vertices hk

private theorem ZhanSharp.sharpFor {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (Fin k ⊕ Fin (2*k+1))}
    (cross : ∀ a b, G.Adj (.inl a) (.inr b))
    (independent : ∀ b d, ¬ G.Adj (.inr b) (.inr d)) :
    ZhanLongest.SharpFor k G := by
  obtain ⟨hconn, hnotconn⟩ := ZhanSharp.connectivity hk cross independent
  obtain ⟨a,b,v,P,C,hP,hC,lp,lc,hinter⟩ := ZhanSharp.witnesses hk cross
  have count_le (s : Finset (Fin k ⊕ Fin (2*k+1))) :
      (s ∩ ZhanSharp.smallPart k).card ≤ k := by
    simpa only [ZhanSharp.smallPart_card] using
      Finset.card_le_card (Finset.inter_subset_right : s ∩ ZhanSharp.smallPart k ⊆ _)
  have all_small (s : Finset (Fin k ⊕ Fin (2*k+1))) (h : 2*k ≤ 2*(s ∩ ZhanSharp.smallPart k).card)
      (x : Fin k) : Sum.inl x ∈ s := by
    have he : s ∩ ZhanSharp.smallPart k = ZhanSharp.smallPart k :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [ZhanSharp.smallPart_card]; omega)
    have hm : Sum.inl x ∈ ZhanSharp.smallPart k := by simp [ZhanSharp.smallPart]
    exact Finset.mem_of_mem_inter_left (he ▸ hm)
  have hpmax (u w) (Q : G.Walk u w) (hQ : Q.IsPath) : Q.length ≤ 2*k := by
    have h := ZhanSharp.path_bound independent Q hQ
    have := count_le Q.support.toFinset
    omega
  have hcmax (w) (D : G.Walk w w) (hD : D.IsCycle) : D.length ≤ 2*k := by
    have h := ZhanSharp.cycle_bound independent D hD
    have := count_le D.support.toFinset
    omega
  refine ⟨hconn,hnotconn,?_,?_,a,b,v,P,C,⟨hP,?_⟩,⟨hC,?_⟩,hinter⟩
  · intro u w Q hQ
    have hmin := hQ.2 a b P hP
    have hlen := hpmax u w Q hQ.1
    refine ⟨by omega, fun x => List.mem_toFinset.mp (all_small Q.support.toFinset ?_ x)⟩
    have := ZhanSharp.path_bound independent Q hQ.1
    omega
  · intro w D hD
    have hmin := hD.2 v C hC
    have hlen := hcmax w D hD.1
    refine ⟨by omega, fun x => List.mem_toFinset.mp (all_small D.support.toFinset ?_ x)⟩
    have := ZhanSharp.cycle_bound independent D hD.1
    omega
  · simpa only [lp] using hpmax
  · simpa only [lc] using hcmax

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  let B := completeBipartiteGraph (Fin k) (Fin (2*k+1))
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let H := B ⊔ SimpleGraph.edge (.inl a) (.inl b)
  have cross (u : Fin k) (v : Fin (2*k+1)) : B.Adj (.inl u) (.inr v) := by simp [B]
  have hcross (u : Fin k) (v : Fin (2*k+1)) : H.Adj (.inl u) (.inr v) :=
    Or.inl (cross u v)
  have independent (u v : Fin (2*k+1)) : ¬ B.Adj (.inr u) (.inr v) := by simp [B]
  have hindependent (u v : Fin (2*k+1)) : ¬ H.Adj (.inr u) (.inr v) := by
    simp [H, SimpleGraph.edge_adj, independent]
  change ZhanLongest.SharpFor k B ∧ ZhanLongest.SharpFor k H ∧ ¬ H.Colorable 2
  refine ⟨ZhanSharp.sharpFor hk cross independent, ZhanSharp.sharpFor hk hcross hindependent, ?_⟩
  rintro ⟨color⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    change (0 : ℕ) = 1 at hv
    omega
  have hedge : H.Adj (.inl a) (.inl b) := Or.inr (by simp [SimpleGraph.edge_adj, hab])
  let c : Fin (2*k+1) := ⟨0, by omega⟩
  have h₁ := color.valid hedge
  have h₂ := color.valid (hcross a c)
  have h₃ := color.valid (hcross b c)
  have h₁' := mt Fin.ext h₁
  have h₂' := mt Fin.ext h₂
  have h₃' := mt Fin.ext h₃
  have := (color (.inl a)).isLt
  have := (color (.inl b)).isLt
  have := (color (.inr c)).isLt
  omega
