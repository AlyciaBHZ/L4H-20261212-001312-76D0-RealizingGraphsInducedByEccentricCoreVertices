import RootedTrees

/- For each internally disjoint path of length two, only three of four edge patterns miss the path. -/
namespace PC
open Classical Finset
noncomputable section
variable {V E : Type} [DecidableEq E]
def avoid (F : Finset E) (S : Finset V) (p q : V → E) :=
  F.powerset.filter fun U : Finset E => ∀ i ∈ S, p i ∉ U ∨ q i ∉ U

lemma avoidBound (F : Finset E) (S : Finset V) (p q : V → E)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hd : ∀ i ∈ S, ∀ j ∈ S, p i ≠ q j)
    (h1 : ∀ i ∈ S, p i ∈ F) (h2 : ∀ i ∈ S, q i ∈ F) :
    (avoid F S p q).card * 4^S.card ≤ 2^F.card * 3^S.card := by
  let L := S.image p ∪ S.image q
  have sub : L ⊆ F := by
    apply union_subset
    · exact image_subset_iff.mpr h1
    · exact image_subset_iff.mpr h2
  have dis : Disjoint (S.image p) (S.image q) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,e⟩ := mem_image.mp hb
    exact hd i hi j hj e.symm
  have cl : L.card = 2*S.card := by
    unfold L
    rw [card_union_of_disjoint dis,card_image_of_injective _ hp,card_image_of_injective _ hq]
    omega
  let f := fun U : Finset E => (U \ L,fun i : S =>
    if p i ∈ U then (1:Fin 3) else if q i ∈ U then 2 else 0)
  have enc : (avoid F S p q).card ≤ ((F \ L).powerset ×ˢ (univ : Finset (S → Fin 3))).card := by
    apply card_le_card_of_injOn f
    · intro U hU
      exact mem_product.mpr ⟨mem_powerset.mpr
        (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hU).1) (Subset.refl _)),mem_univ _⟩
    · intro U hu W hw eq
      have e1 := congrArg Prod.fst eq
      have e2 := congrArg Prod.snd eq
      change U \ L = W \ L at e1
      have aux (i) (hi : i ∈ S) : (p i ∈ U ↔ p i ∈ W) ∧ (q i ∈ U ↔ q i ∈ W) := by
        have a := (mem_filter.mp hu).2 i hi
        have b := (mem_filter.mp hw).2 i hi
        have e := congrFun e2 ⟨i,hi⟩
        simp only [f] at e
        split_ifs at e <;> first | contradiction | tauto
      ext x
      by_cases hx : x ∈ L
      · rcases mem_union.mp hx with hx|hx <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        · exact (aux i hi).1
        · exact (aux i hi).2
      · have he : x ∈ U \ L ↔ x ∈ W \ L := by rw [e1]
        simpa [hx] using he
  simp only [card_product,card_powerset,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe] at enc
  apply (Nat.mul_le_mul_right _ enc).trans
  rw [mul_right_comm,← show (2:ℕ)^(2*S.card) = 4^S.card by rw [pow_mul]; rfl,
    ← pow_add,← cl,card_sdiff_add_card_eq_card sub]
end
end PC

/- A union bound gives a strict three-quarter lower bound on the fraction of spanning choices connecting every pair. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section

lemma expbound {k : ℕ} (hk : 32 ≤ k) : 4 * (8*k)^2 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

lemma geometric {k : ℕ} (hk : 32 ≤ k) : 4 * (8*k)^2 * 3^(4*k) < 4^(4*k) := by
  have ht : (2*3^4:ℕ) ≤ 4^4 := by decide
  rw [pow_mul,pow_mul]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left ht k)
  rw [mul_pow 2 (3^4)]
  exact Nat.mul_lt_mul_of_pos_right (expbound hk) (by positivity)

lemma makeAvoid {A E : Type} [DecidableEq E] {F W : Finset E} {S : Finset A} {p q : A → E}
    (hw : W ∈ F.powerset) (h : ∀ z, p z ∈ W → q z ∉ W) : W ∈ avoid F S p q :=
  mem_filter.mpr ⟨hw,fun z _ => or_iff_not_imp_left.mpr (fun e => h z (not_not.mp e))⟩

variable {V : Type} [Fintype V] [DecidableEq V]
def edges (K : SimpleGraph V) (U : Finset V) :=
  univ.filter (fun e : Sym2 V => e ∈ K.edgeSet ∧ ∀ x ∈ e, x ∈ U)
lemma edgeIn {K : SimpleGraph V} {U : Finset V} {x y : V} :
    s(x,y) ∈ edges K U ↔ K.Adj x y ∧ x ∈ U ∧ y ∈ U := by
  simp [edges,Sym2.mem_iff]

def robust (U : Finset V) (F : Finset (Sym2 V)) :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ z, s(x,z) ∈ F ∧ s(y,z) ∈ F

lemma many (K : SimpleGraph V) (U : Finset V) (k : ℕ) (hk : 32 ≤ k)
    (hn : Fintype.card V = 8*k)
    (hd : ∀ x y : V, ∃ S : Finset V, S.card = 4*k ∧ ∀ z ∈ S, z ∈ U ∧ K.Adj x z ∧ K.Adj y z) :
    3 * 2^(edges K U).card <
      4 * (((edges K U).powerset).filter (robust U)).card := by
  choose S hs had using hd
  let F := edges K U
  let D := (U ×ˢ U).filter (fun p => p.1 ≠ p.2)
  let bad (p : V × V) := avoid F (S p.1 p.2) (fun z => s(p.1,z)) (fun z => s(p.2,z))
  have each (p : V × V) (hp : p ∈ D) :
      (bad p).card * 4^(4*k) ≤ 2^F.card * 3^(4*k) := by
    obtain ⟨⟨hx,hy⟩,hne⟩ := show (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 ≠ p.2 from by simpa [D] using hp
    rw [← hs p.1 p.2]
    apply avoidBound
    · exact fun i j e => by rw [Sym2.eq_iff] at e; grind
    · exact fun i j e => by rw [Sym2.eq_iff] at e; grind
    · intro i hi j hj e
      have hn := (had p.1 p.2 j hj).2.1.ne
      rw [Sym2.eq_iff] at e
      grind
    · intro i hi
      exact edgeIn.mpr ⟨(had _ _ _ hi).2.1,hx,(had _ _ _ hi).1⟩
    · intro i hi
      exact edgeIn.mpr ⟨(had _ _ _ hi).2.2,hy,(had _ _ _ hi).1⟩
  let B := F.powerset.filter fun W => ¬robust U W
  have sub : B ⊆ D.biUnion bad := by
    intro W hw
    obtain ⟨hW,hb⟩ := mem_filter.mp hw
    unfold robust at hb
    push Not at hb
    obtain ⟨x,hx,y,hy,hne,hbad⟩ := hb
    refine mem_biUnion.mpr ⟨(x,y),by simp [D,hx,hy,hne],?_⟩
    exact makeAvoid hW hbad
  have tot := (card_le_card sub).trans card_biUnion_le
  have hc : D.card ≤ (8*k)^2 := by
    simpa [Fintype.card_prod,hn,pow_two] using card_le_univ D
  have htot : B.card * 4^(4*k) ≤ (8*k)^2 * (2^F.card * 3^(4*k)) := by
    apply (Nat.mul_le_mul_right _ tot).trans
    rw [sum_mul]
    apply (sum_le_sum each).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  have small : 4 * B.card < 2^F.card := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (4^(4*k)))
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left 4 htot).trans_lt
    have he := Nat.mul_lt_mul_of_pos_left (geometric hk) (by positivity : 0 < 2^F.card)
    convert he using 1; ring
  have ht := card_filter_add_card_filter_not (s:=F.powerset) (robust U)
  rw [card_powerset] at ht
  change 3 * 2^F.card < 4 * (F.powerset.filter (robust U)).card
  unfold B at small
  omega
end
end PC

/- Use only connected subgraphs with at least two vertices in the deletion identity. This does not affect counts for distinct endpoints. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V}
def family (G : SimpleGraph V) (U : Finset V) :=
  univ.filter fun K : G.Subgraph => K.Connected ∧ K.verts.Nontrivial ∧ K.verts ⊆ (U : Set V)
def mass (G : SimpleGraph V) (U : Finset V) := ∑ H ∈ family G U, wt H
lemma inFam {K : G.Subgraph} {U : Finset V} :
    K ∈ family G U ↔ K.Connected ∧ K.verts.Nontrivial ∧ K.verts ⊆ (U : Set V) := by simp [family]

lemma incident {K : G.Subgraph} (hc : K.Connected) (ht : K.verts.Nontrivial) (x : V) :
    x ∈ K.verts ↔ ∃ y, K.Adj x y := by
  constructor
  · intro hx
    by_contra! hn
    have all (y) (hy : y ∈ K.verts) : x = y := by
      refine spread hc (fun z => x = z) ?_ hx hy rfl
      rintro a b e rfl
      exact (hn b e).elim
    obtain ⟨a,ha,b,hb,ne⟩ := ht
    exact ne ((all a ha).symm.trans (all b hb))
  · rintro ⟨y,e⟩;exact e.fst_mem

omit [Fintype V] in
lemma mapConn (e : G ≃g G) (K : G.Subgraph) (hc : K.Connected) : (K.map e.toHom).Connected := by
  obtain ⟨a,ha⟩ := hc.nonempty
  refine joined ⟨e a,a,ha,rfl⟩ ?_
  rintro P h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hp
  exact spread hc (fun t => P (e t)) (fun u v a => h _ _ ⟨u,v,a,rfl,rfl⟩) hx hy hp

omit [Fintype V] in
lemma mapInv (e : G ≃g G) (K : G.Subgraph) :
    (K.map e.toHom).map e.symm.toHom = K := by
  rw [← Subgraph.map_comp]
  have hid : e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id := by ext; simp
  rw [hid,Subgraph.map_id]

omit [Fintype V] in
lemma mapWt (e : G ≃g G) (K : G.Subgraph) : wt (K.map e.toHom) = wt K := by
  unfold wt
  congr 1
  exact Nat.card_congr (Equiv.Set.imageOfInjOn _ _ e.injective.injOn).symm

lemma massIso (e : G ≃g G) (U W : Finset V) (he : ∀ x, e x ∈ W ↔ x ∈ U) :
    mass G U = mass G W := by
  have aux (f : G ≃g G) (P Q : Finset V) (hf : ∀ x, f x ∈ Q ↔ x ∈ P)
      (K : G.Subgraph) (hk : K ∈ family G P) : K.map f.toHom ∈ family G Q := by
    obtain ⟨hc,ht,hs⟩ := inFam.mp hk
    refine inFam.mpr ⟨mapConn f K hc,?_,?_⟩
    · obtain ⟨a,ha,b,hb,hn⟩ := ht
      exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,f.injective.ne hn⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (hf x).mpr (hs hx)
  unfold mass
  refine sum_bij' (fun K _ => K.map e.toHom) (fun K _ => K.map e.symm.toHom) ?_ ?_ ?_ ?_ ?_
  · exact aux e U W he
  · exact aux e.symm W U (fun x => by simpa using (he (e.symm x)).symm)
  · exact fun K _ => mapInv e K
  · exact fun K _ => mapInv e.symm K
  · exact fun K _ => (mapWt e K).symm

lemma deletion [DecidableEq V] (G : SimpleGraph V) (x y : V) (hne : x ≠ y) :
    pair G x y + mass G (univ.erase x) + mass G (univ.erase y) =
      mass G univ + mass G ((univ.erase x).erase y) := by
  unfold pair hits mass family
  simp only [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro K _
  have one (v : V) : K.verts ⊆ (↑(univ.erase v) : Set V) ↔ v ∉ K.verts := by
    simp [Set.subset_def]; grind
  have two : K.verts ⊆ (↑((univ.erase x).erase y) : Set V) ↔ x ∉ K.verts ∧ y ∉ K.verts := by
    simp [Set.subset_def]; grind
  have hh : x ∈ K.verts → y ∈ K.verts → K.verts.Nontrivial := fun a b => ⟨_,a,_,b,hne⟩
  simp only [one,two,coe_univ,Set.subset_univ, and_true]
  split_ifs <;> simp_all
end
end PC

/- A connected nonsingleton is determined by its edge set. Its weight is at most the weight of a spanning choice. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def cap (G : SimpleGraph V) (U : Finset V) := 2^(edges G U).card * 4^U.card
def Eset (H : G.Subgraph) : Finset (Sym2 V) := H.edgeSet.toFinset
omit [DecidableEq V] in
lemma memE {H : G.Subgraph} {x y : V} : s(x,y) ∈ Eset H ↔ H.Adj x y := by
  simp [Eset]
lemma upperMass (G : SimpleGraph V) (U : Finset V) : mass G U ≤ cap G U := by
  have small : (family G U).card ≤ ((edges G U).powerset).card := by
    apply card_le_card_of_injOn Eset
    · intro H hH
      obtain ⟨hc,hn,hv⟩ := inFam.mp hH
      apply mem_powerset.mpr
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have ha := memE.mp he
        exact edgeIn.mpr ⟨ha.adj_sub,hv ha.fst_mem,hv ha.snd_mem⟩
    · intro H hH L hL e
      obtain ⟨hc,hn,_⟩ := inFam.mp hH
      obtain ⟨lc,ln,_⟩ := inFam.mp hL
      have eq : H.Adj = L.Adj := by
        funext x y
        exact propext (memE.symm.trans (by rw [e,memE]))
      apply Subgraph.ext _ eq
      ext x
      rw [incident hc hn,incident lc ln,eq]
  rw [card_powerset] at small
  calc
    _ ≤ ∑ _H ∈ family G U, 4^U.card := by
      apply sum_le_sum
      intro H hH
      have sub := (inFam.mp hH).2.2
      apply Nat.pow_le_pow_right (by decide : 0 < 4)
      simpa using Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)
    _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ small

def spanning (G : SimpleGraph V) (U : Finset V) (F : Finset (Sym2 V))
    (hf : F ⊆ edges G U) : G.Subgraph where
  verts := U
  Adj x y := s(x,y) ∈ F
  adj_sub := fun e => (edgeIn.mp (hf e)).1
  edge_vert := fun e => (edgeIn.mp (hf e)).2.1
  symm := ⟨fun x y e => by rw [Sym2.eq_swap];exact e⟩
lemma spanningConn {U : Finset V} {F : Finset (Sym2 V)} (hf : F ⊆ edges G U)
    (hu : U.Nonempty) (hr : robust U F) : (spanning G U F hf).Connected := by
  refine joined hu ?_
  intro P hs x hx y hy h
  by_cases e : x = y
  · rwa [← e]
  obtain ⟨z,h1,h2⟩ := hr x hx y hy e
  exact hs z y ((spanning G U F hf).adj_symm h2) (hs x z h1 h)

structure Dense (K : SimpleGraph V) (k : ℕ) : Prop where
  big : 32 ≤ k
  size : Fintype.card V = 8*k
  common : ∀ U : Finset V, Fintype.card V ≤ U.card + 2 →
    ∀ x y : V, ∃ S : Finset V, S.card = 4*k ∧ ∀ z ∈ S, z ∈ U ∧ K.Adj x z ∧ K.Adj y z

lemma lower {k : ℕ} (d : Dense G k) (U : Finset V) (hu : Fintype.card V ≤ U.card + 2)
    (L : Finset G.Subgraph)
    (sub : ∀ H : G.Subgraph, H.Connected → H.verts = ↑U → H ∈ L) :
    3 * cap G U < 4 * ∑ H ∈ L, wt H := by
  let A := (edges G U).powerset.filter (robust U)
  let B := L.filter fun H => H.verts = ↑U
  have hk := d.big
  have hn := d.size
  have up : U.Nonempty := card_pos.mp (by omega)
  have hl : A.card ≤ B.card := by
    let f := fun F (h : F ∈ A) => spanning G U F (mem_powerset.mp (mem_filter.mp h).1)
    apply card_le_card_of_injOn (fun F => if h : F ∈ A then f F h else ⊥)
    · intro F hF
      change F ∈ A at hF
      simp only [dite_eq_left hF]
      exact mem_filter.mpr ⟨sub _ (spanningConn _ up (mem_filter.mp hF).2) rfl,rfl⟩
    · intro F hF J hJ he
      change F ∈ A at hF
      change J ∈ A at hJ
      simp only [dite_eq_left hF,dite_eq_left hJ] at he
      ext e
      induction e using Sym2.inductionOn with
      | _ x y =>
        change (f F hF).Adj x y ↔ (f J hJ).Adj x y
        rw [he]
  have hw : A.card * 4^U.card ≤ ∑ H ∈ L, wt H := by
    apply (Nat.mul_le_mul_right _ hl).trans
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show B ⊆ L from filter_subset _ _))
    apply sum_le_sum
    intro H hH
    unfold wt
    rw [(mem_filter.mp hH).2]
    simp
  have hmany : 3 * 2^(edges G U).card < 4*A.card := many G U k hk hn (d.common U hu)
  unfold cap
  rw [← mul_assoc]
  apply (Nat.mul_lt_mul_of_pos_right hmany (by positivity : 0 < 4^U.card)).trans_le
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 4 hw
end
end PC

/- The two sets of incident edges overlap precisely on the edge joining the deleted vertices, if present. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
def starE (G : SimpleGraph V) (x : V) := (edges G univ).filter fun e => x ∈ e

lemma starCard (G : SimpleGraph V) (x : V) :
    (starE G x).card = (univ.filter fun z => G.Adj x z).card := by
  symm
  apply card_bij (fun z _ => s(x,z))
  · intro z hz
    simp [starE,edgeIn,(mem_filter.mp hz).2]
  · intro a _ b _ e
    rw [Sym2.eq_iff] at e
    grind
  · intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp [starE,edgeIn,Sym2.mem_iff] at he
      rcases he with ⟨h,rfl|rfl⟩
      · exact ⟨b,by simp [h],rfl⟩
      · exact ⟨a,by simp [h.symm],Sym2.eq_swap⟩

lemma starIso (e : G ≃g G) (x : V) :
    (starE G (e x)).card = (starE G x).card := by
  rw [starCard,starCard]
  symm
  apply card_bij (fun z _ => e z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,e.map_adj_iff.mpr (mem_filter.mp hz).2⟩
  · exact fun _ _ _ _ h => e.injective h
  · intro a ha
    obtain ⟨z,rfl⟩ := e.surjective a
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,e.map_adj_iff.mp (mem_filter.mp ha).2⟩,rfl⟩

def omit2 (x y : V) := (univ.erase x).erase y
lemma omitCard {x y : V} (h : x ≠ y) : (omit2 x y).card + 2 = Fintype.card V := by
  have ha := card_erase_add_one (mem_univ x)
  have hb := card_erase_add_one (show y ∈ univ.erase x by simp [h.symm])
  unfold omit2
  rw [card_univ] at ha
  omega

lemma edgeErase (G : SimpleGraph V) (x y : V) (h : x ≠ y) :
    (edges G (omit2 x y)).card + (starE G x).card + (starE G y).card =
      (edges G univ).card + if G.Adj x y then 1 else 0 := by
  have sub : starE G x ∪ starE G y ⊆ edges G univ :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have ee : edges G (omit2 x y) = edges G univ \ (starE G x ∪ starE G y) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp [edgeIn,omit2,starE,Sym2.mem_iff]; grind
  have eq : starE G x ∩ starE G y = if G.Adj x y then {s(x,y)} else ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      split <;> simp [starE,edgeIn,Sym2.mem_iff] <;> grind [SimpleGraph.adj_comm]
  have hi := card_union_add_card_inter (starE G x) (starE G y)
  rw [eq] at hi
  rw [ee]
  have := card_sdiff_add_card_eq_card sub
  split_ifs at * <;> simp at hi <;> omega

structure Homog (G : SimpleGraph V) : Prop where
  move : ∀ x y : V, ∃ e : G ≃g G, e x = y

lemma Homog.single (h : Homog G) (x y : V) : mass G (univ.erase x) = mass G (univ.erase y) := by
  obtain ⟨e,rfl⟩ := h.move x y
  exact massIso e _ _ (by intro z; simp)
lemma Homog.stars (h : Homog G) (x y : V) : (starE G x).card = (starE G y).card := by
  obtain ⟨e,rfl⟩ := h.move x y
  exact (starIso e x).symm
end
end PC

/- Deleting an adjacent pair leaves twice as many edge subsets as deleting a nonadjacent pair. The weighted counts are therefore strictly ordered. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

lemma Dense.low (d : Dense G k) (x y : V) : 3 * cap G univ < 4 * pair G x y := by
  apply lower d univ (by simp)
  intro H hc hv
  exact inHits.mpr ⟨hc,by simp [hv],by simp [hv]⟩

lemma Dense.cut (d : Dense G k) (x y : V) (hn : x ≠ y) :
    3 * cap G (omit2 x y) < 4 * mass G (omit2 x y) := by
  have hc := omitCard hn
  apply lower d _ hc.ge
  intro H hh hv
  apply inFam.mpr
  refine ⟨hh,?_,hv.le⟩
  rw [hv]
  have := d.big
  have := d.size
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (omit2 x y).card by omega)
  exact ⟨a,ha,b,hb,ne⟩

lemma topPair (G : SimpleGraph V) {x y : V} (hne : x ≠ y) :
    pair G x y ≤ cap G univ := by
  apply le_trans _ (upperMass G univ)
  apply sum_le_sum_of_subset
  intro H hh
  obtain ⟨hc,ha,hb⟩ := inHits.mp hh
  exact inFam.mpr ⟨hc,⟨x,ha,y,hb,hne⟩,by simp⟩

lemma sep (d : Dense G k) (g : Homog G) {u v x y : V} (hne : u ≠ v)
    (no : ¬G.Adj u v) (yes : G.Adj x y) : pair G u v < pair G x y := by
  have eq : cap G (omit2 x y) = 2 * cap G (omit2 u v) := by
    have h1 := edgeErase G x y yes.ne
    have h2 := edgeErase G u v hne
    rw [ite_eq_left yes,g.stars x u,g.stars y v] at h1
    rw [ite_eq_right no] at h2
    have h3 := omitCard hne
    have h4 := omitCard yes.ne
    unfold cap
    rw [show (edges G (omit2 x y)).card = (edges G (omit2 u v)).card+1 by omega,
      show (omit2 x y).card = (omit2 u v).card by omega,pow_succ]
    ring
  have big := d.cut x y yes.ne
  rw [eq] at big
  have small := upperMass G (omit2 u v)
  have ha := deletion G u v hne
  have hb := deletion G x y yes.ne
  rw [g.single x u,g.single y v] at hb
  unfold omit2 at *
  omega

lemma shift (g : Homog G) (e : G ≃g G) {x y : V} (hn : x ≠ y) :
    pair G (e x) (e y) = pair G x y := by
  have he := deletion G (e x) (e y) (e.injective.ne hn)
  have h := deletion G x y hn
  have eq : mass G ((univ.erase x).erase y) = mass G ((univ.erase (e x)).erase (e y)) := by
    apply massIso e
    simp
  rw [g.single (e x) x,g.single (e y) y,← eq] at he
  omega

omit [DecidableEq V] in
lemma Dense.connected (d : Dense G k) [Nonempty V] : G.Connected := by
  constructor
  intro a b
  obtain ⟨S,hs,he⟩ := d.common univ (by simp) a b
  have := d.big
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  exact (he z hz).2.1.reachable.trans (he z hz).2.2.symm.reachable
end
end PC
