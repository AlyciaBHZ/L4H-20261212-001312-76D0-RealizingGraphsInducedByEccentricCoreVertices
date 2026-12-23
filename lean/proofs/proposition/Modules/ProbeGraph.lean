import DenseCounts

/- Use three copies of the binary vector space indexed by the input vertices. Unit vectors in any one copy induce the input graph. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
abbrev Bin := ZMod 2
abbrev Tag := Fin 3 → Bin
abbrev Pad := Fin 10 → Bin
abbrev Vec (V : Type) := V → Bin
abbrev Cube (V : Type) := Fin 3 → Vec V
abbrev Space (V : Type) := Pad × Tag × Cube V

variable {V : Type}
lemma twice (x : Space V) : x + x = 0 := by
  have e : ∀ a : Bin, a+a=0 := by decide
  apply Prod.ext
  · funext i; exact e _
  apply Prod.ext
  · funext i; exact e _
  · funext i j; exact e _

def far (z : Tag) := ∃ i j, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0
instance (z : Tag) : Decidable (far z) := by unfold far;infer_instance
lemma tagMove : ∀ z : Tag, ∃ u : Tag, u ≠ 0 ∧ ¬ far u ∧
    (z = 0 ∨ far (z+u)) := by decide +kernel

def double (d : Cube V) := ∃ i j, i ≠ j ∧ d i ≠ 0 ∧ d j ≠ 0
def allow (G : SimpleGraph V) (d : Space V) :=
  d.1 ≠ 0 ∨ far d.2.1 ∨ (d.2.1 ≠ 0 ∧ d.2.2 ≠ 0) ∨ double d.2.2 ∨
    ∃ i u v, G.Adj u v ∧ d.2.2 i u ≠ 0 ∧ d.2.2 i v ≠ 0
lemma deny (G : SimpleGraph V) : ¬allow G 0 := by simp [allow,far,double]

def base (G : SimpleGraph V) : SimpleGraph (Space V) where
  Adj x y := allow G (x+y)
  symm := ⟨fun x y => by rw [add_comm]; exact id⟩
  loopless := ⟨fun x => by rw [twice]; exact deny G⟩

def translation (G : SimpleGraph V) (d : Space V) : base G ≃g base G where
  toEquiv := Equiv.addRight d
  map_rel_iff' := by
    intro x y
    change allow G (x+d+(y+d)) ↔ allow G (x+y)
    rw [add_add_add_comm,twice,add_zero]

def mark (i : Fin 3) (u : V) : Space V :=
  (0,0,fun j v => if j=i ∧ v=u then 1 else 0)

lemma coord (i : Fin 3) (u v : V) (j : Fin 3) (w : V)
    (h : (mark i u + mark i v).2.2 j w ≠ 0) :
    j = i ∧ (w = u ∨ w = v) := by
  simp only [mark,Prod.snd_add,Pi.add_apply] at h
  split_ifs at h <;> simp_all

lemma marked (G : SimpleGraph V) (i : Fin 3) (u v : V) :
    (base G).Adj (mark i u) (mark i v) ↔ G.Adj u v := by
  constructor
  · intro h
    have one (j) (hj : (mark i u + mark i v).2.2 j ≠ 0) : j = i := by
      obtain ⟨w,hw⟩ := Function.ne_iff.mp hj
      exact (coord i u v j w hw).1
    rcases h with h|h|h|⟨a,b,ne,ha,hb⟩|⟨a,x,y,he,hx,hy⟩
    · simp [mark] at h
    · simp [mark,far] at h
    · simp [mark] at h
    · exact (ne ((one _ ha).trans (one _ hb).symm)).elim
    · have ha := (coord i u v a x hx).2
      have hb := (coord i u v a y hy).2
      have := he.ne
      grind [SimpleGraph.adj_comm]
  · intro h
    have ne := h.ne
    right; right; right; right
    exact ⟨i,u,v,h,by simp [mark,ne],by simp [mark,ne.symm]⟩

def marks (i : Fin 3) : V ↪ Space V where
  toFun := mark i
  inj' := by
    intro u v he
    have h := congrArg (fun z : Space V => z.2.2 i u) he
    by_contra hn
    simp [mark,hn] at h
end
end PC

/- Choose a factor where the minimizing step translates every selected vertex to a common neighbor. A tag flip gives each outsider a nonadjacent probe. -/
namespace PC
open SimpleGraph Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}

lemma same {r : Space V} {i j : Fin 3} (h : j ≠ i) (u v : V) :
    (mark i u + r + mark i v).2.2 j = r.2.2 j := by
  funext w
  simp [mark,h]

lemma pick {r : Space V} (hr : allow G r) :
    ∃ i, ∀ u v : V, (base G).Adj (mark i u + r) (mark i v) := by
  by_cases he : ∃ i, r.2.2 i = 0
  · obtain ⟨i,hi⟩ := he
    refine ⟨i,fun u v => ?_⟩
    let z := mark i u + r + mark i v
    change allow G z
    have pad : z.1 = r.1 := by simp [z,mark]
    have tag : z.2.1 = r.2.1 := by simp [z,mark]
    have keep (j : Fin 3) (hj : r.2.2 j ≠ 0) : z.2.2 j ≠ 0 := by
      have jne : j ≠ i := by rintro rfl; contradiction
      exact (same jne u v).trans_ne hj
    unfold allow
    rw [pad,tag]
    rcases hr with h|h|⟨a,b⟩|⟨a,b,ne,ha,hb⟩|⟨j,x,y,hxy,hx,hy⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp b
      exact .inr (.inr (.inl ⟨a,fun e => keep j hj (congrFun e j)⟩))
    · exact .inr (.inr (.inr (.inl ⟨a,b,ne,keep _ ha,keep _ hb⟩)))
    · have jne : j ≠ i := by rintro rfl; rw [hi] at hx; exact hx rfl
      right;right;right;right
      refine ⟨j,x,y,hxy,?_,?_⟩
      · unfold z; rwa [same jne u v]
      · unfold z; rwa [same jne u v]
  · push Not at he
    refine ⟨0,fun u v => ?_⟩
    right;right;right;left
    exact ⟨1,2,by decide,(same (r:=r) (by decide : (1:Fin 3) ≠ 0) u v).trans_ne (he 1),
      (same (r:=r) (by decide : (2:Fin 3) ≠ 0) u v).trans_ne (he 2)⟩

def probe (G : SimpleGraph V) (i : Fin 3) (x : Space V) : Bool :=
  decide (∀ v : V, (base G).Adj x (mark i v))

lemma outside (G : SimpleGraph V) (i : Fin 3) (y : Space V)
    (hy : y ∉ Set.range (mark (V:=V) i)) :
    ∃ z, probe G i z = true ∧ y ≠ z ∧ ¬(base G).Adj y z := by
  obtain ⟨u,hn,hf,he⟩ := tagMove y.2.1
  let d : Space V := (0,u,0)
  let z := y+d
  have hd : d ≠ 0 := fun e => hn (congrArg (fun t : Space V => t.2.1) e)
  have eq : y+z = d := by rw [show z = y+d from rfl,← add_assoc,twice,zero_add]
  refine ⟨z,?_,fun e => hd (eq.symm.trans (by rw [← e,twice])),?_⟩
  · unfold probe
    apply decide_eq_true
    intro v
    change allow G (z + mark i v)
    have htag : (z+mark i v).2.1 = y.2.1+u := by simp [z,d,mark]
    unfold allow
    rw [htag]
    rcases he with e|e
    · rw [e,zero_add]
      by_cases h : (z+mark i v).1 = 0
      · right;right;left
        refine ⟨hn,fun hh => hy ⟨v,?_⟩⟩
        apply Prod.ext
        · simpa [z,d,mark] using h.symm
        · apply Prod.ext
          · exact e.symm
          · have h0 : (y + mark i v).2.2 = 0 := by simpa [z,d] using hh
            have h1 := congrArg (fun t : Space V => t.2.2) (twice (mark i v))
            exact add_right_cancel (show (mark i v).2.2 + (mark i v).2.2 = y.2.2 + (mark i v).2.2 from
              h1.trans h0.symm)
      · exact .inl h
    · exact .inr (.inl e)
  · change ¬allow G (y+z)
    rw [eq]
    simp [allow,d,hf,double]
end
end PC

/- The first ten bits provide many common neighbors even after deleting two vertices. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type}

lemma transitive (G : SimpleGraph V) [Fintype V] : Homog (base G) := by
  constructor
  intro x y
  exact ⟨translation G (x+y),show x+(x+y)=y by rw [← add_assoc,twice,zero_add]⟩

lemma denseSpace (G : SimpleGraph V) [Fintype V] :
    Dense (base G) (128 * Fintype.card (Tag × Cube V)) := by
  let a := Fintype.card (Tag × Cube V)
  have ha : 0 < a := Fintype.card_pos
  have hc : Fintype.card Pad = 1024 := by simp [Pad,Bin,ZMod.card]
  have he : Fintype.card (Space V) = 1024*a := by
    change Fintype.card (Pad × (Tag × Cube V)) = _
    rw [Fintype.card_prod,hc]
  refine ⟨by change 32 ≤ 128*a;omega,by change _ = 8*(128*a);omega,?_⟩
  intro U hu x y
  let P := ((univ : Finset Pad).erase x.1).erase y.1
  let L : Finset (Space V) := P ×ˢ univ
  have hp : 1022 ≤ P.card := by
    have h := pred_card_le_card_erase (s:=univ) (a:=x.1)
    have g := pred_card_le_card_erase (s:=univ.erase x.1) (a:=y.1)
    rw [card_univ,hc] at h
    unfold P
    omega
  have hl : 1022*a ≤ L.card := by
    unfold L
    rw [card_product,card_univ]
    exact Nat.mul_le_mul_right _ hp
  have hb := card_union_add_card_inter L U
  have hg := card_le_univ (L ∪ U)
  obtain ⟨S,hs,hn⟩ := exists_subset_card_eq (show 4*(128*a) ≤ (L ∩ U).card by omega)
  refine ⟨S,hn,fun z hz => ?_⟩
  obtain ⟨h1,h2⟩ := mem_inter.mp (hs hz)
  have h3 := (mem_product.mp h1).1
  simp only [P,mem_erase] at h3
  have hit (w : Space V) (hne : z.1 ≠ w.1) : (base G).Adj w z := by
    left
    intro e
    apply hne
    have h := congrArg (fun p : Space V => p.1) (twice w)
    exact add_left_cancel (show w.1+z.1 = w.1+w.1 from e.trans h.symm)
  exact ⟨h2,hit x h3.2.1,hit y h3.1⟩
end
end PC

/- Translate the least adjacent count, then apply the rooted tree construction. -/
namespace PC
open Classical SimpleGraph Finset
noncomputable section
variable {V : Type} [Fintype V]

omit [Fintype V] in
lemma checkProbe (G : SimpleGraph V) (i : Fin 3) (y : Space V) :
    probe G i y = true ↔ ∀ v, (base G).Adj y (mark i v) := by simp [probe]

theorem chosen (G : SimpleGraph V) :
    ∃ (i : Fin 3) (m : ℕ), Select (base G) (Set.range (mark i)) (probe G i) m := by
  let K := base G
  have d := denseSpace G
  have g := transitive G
  let S := univ.filter fun r => K.Adj 0 r
  have hn : S.Nonempty := by
    obtain ⟨W,hw,he⟩ := d.common univ (by simp) 0 0
    have := d.big
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < W.card by omega)
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,(he z hz).2.1⟩⟩
  obtain ⟨r,hr,least⟩ := exists_min_image S (pair K 0) hn
  have ha : K.Adj 0 r := (mem_filter.mp hr).2
  obtain ⟨i,hi⟩ := pick (G:=G) (show allow G r by simpa [K,base] using ha)
  refine ⟨i,pair K 0 r,?_⟩
  constructor
  · have := d.low 0 r
    change 3 * cap K univ < 4 * pair K 0 r at this
    omega
  · intro x y
    change pair K 0 r ≤ 2 * pair K x y
    have hu := topPair K ha.ne
    have hl := d.low x y
    change 3 * cap K univ < 4 * pair K x y at hl
    omega
  · intro x hx y hy
    obtain ⟨v,rfl⟩ := hx
    have hxy : K.Adj (mark i v) y := (((checkProbe _ _ _).mp hy) v).symm
    let e := translation G (mark i v)
    have e0 : e (mark i v) = 0 := twice _
    have hm := e.map_adj_iff.mpr hxy
    rw [e0] at hm
    have he := shift g e hxy.ne
    rw [e0] at he
    exact (least _ (mem_filter.mpr ⟨mem_univ _,hm⟩)).trans_eq he
  · intro x
    by_cases hx : x ∈ Set.range (mark (V:=V) i)
    · have hp : probe G i (x+r) = true := by
        obtain ⟨u,rfl⟩ := hx
        exact (checkProbe _ _ _).mpr (hi u)
      have he := shift g (translation G x) ha.ne
      change pair K (0+x) (r+x) = pair K 0 r at he
      rw [zero_add,add_comm r x] at he
      exact ⟨x+r,hp,(by intro e; exact ha.ne (add_left_cancel (by simpa using e : x+0=x+r))),
        he.le,fun h => (h hx).elim⟩
    · obtain ⟨y,hy,hne,hno⟩ := outside G i x hx
      have hs := sep d g hne hno ha
      exact ⟨y,hy,hne,hs.le,fun _ => hs⟩

theorem existsHost (G : SimpleGraph V) [Nonempty V] :
    ∃ (A : Type) (K : SimpleGraph A), Finite A ∧ K.Connected ∧
    Nonempty (G ≃g K.induce (Core K)) := by
  obtain ⟨i,m,hs⟩ := chosen G
  exact ⟨_,_,inferInstance,realize hs (denseSpace G).connected (marks i) rfl (marked G i)⟩
end
end PC
