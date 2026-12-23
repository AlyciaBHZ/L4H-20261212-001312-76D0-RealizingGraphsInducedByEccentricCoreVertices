import Mathlib

/- Pandey and Patra, arXiv 2110.00738v1, Question 3.37. The four local states describe a three-edge path at a probe, or two leaves elsewhere. -/
namespace PC
open SimpleGraph Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}

lemma spread {H : G.Subgraph} (hc : H.Connected) (P : V → Prop)
    (step : ∀ x y, H.Adj x y → P x → P y) {x y : V} (hx : x ∈ H.verts)
    (hy : y ∈ H.verts) (hp : P x) : P y := by
  have aux {a b : H.verts} (w : H.coe.Walk a b) : P a → P b := by
    induction w with
    | nil => exact id
    | cons e w ih => exact fun h => ih (step _ _ e h)
  obtain ⟨w⟩ := hc.coe.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  exact aux w hp

lemma joined {H : G.Subgraph} (hn : H.verts.Nonempty)
    (h : ∀ P : V → Prop, (∀ x y, H.Adj x y → P x → P y) →
      ∀ x ∈ H.verts, ∀ y ∈ H.verts, P x → P y) : H.Connected := by
  rw [Subgraph.connected_iff',connected_iff,Set.nonempty_coe_sort]
  refine ⟨?_,hn⟩
  intro u v
  let P := fun y => ∃ hy : y ∈ H.verts, H.coe.Reachable u ⟨y,hy⟩
  have hs : ∀ x y, H.Adj x y → P x → P y := by
    rintro x y e ⟨hx,hp⟩
    exact ⟨e.snd_mem,hp.trans (SimpleGraph.Adj.reachable (show H.coe.Adj ⟨x,hx⟩ ⟨y,e.snd_mem⟩ from e))⟩
  obtain ⟨_,hw⟩ := h P hs u u.property v v.property ⟨u.property,.rfl⟩
  exact hw

abbrev I := Fin 4
def valid (b : Bool) (i : I) := b = true ∨ i ≠ 3
instance (b : Bool) (i : I) : Decidable (valid b i) := by unfold valid;infer_instance
def down (b : Bool) (i k : I) : Prop :=
  i = 0 ∨ i = k ∨ (b = true ∧ i < k)
instance (b : Bool) (i k : I) : Decidable (down b i k) := by unfold down;infer_instance

def edge (b : Bool) (i k : I) : Prop :=
  if b then i.val+1 = k.val ∨ k.val+1 = i.val else
    (i = 0 ∧ k ≠ 0) ∨ (k = 0 ∧ i ≠ 0)
instance (b : Bool) (i k : I) : Decidable (edge b i k) := by unfold edge;infer_instance

def has (b : Bool) (c i : I) : Prop :=
  if b then i ≤ c else
    i = 0 ∨ (i = 1 ∧ (c = 1 ∨ c = 3)) ∨ (i = 2 ∧ (c = 2 ∨ c = 3))
instance (b : Bool) (c i : I) : Decidable (has b c i) := by unfold has;infer_instance
lemma hasRoot : ∀ b c, has b c 0 := by decide
lemma hasValid : ∀ b c i, has b c i → valid b i := by decide
lemma hasDown : ∀ b c i k, has b c i → down b k i → has b c k := by decide
lemma uniqueState : ∀ b c d, (∀ i, has b c i ↔ has b d i) → c = d := by decide
lemma states : ∀ b (s : Finset I), 0 ∈ s → (∀ i ∈ s, valid b i) →
    (∀ i ∈ s, ∀ k, down b k i → k ∈ s) → ∃ c, ∀ i, i ∈ s ↔ has b c i := by decide +kernel
lemma cross : ∀ b i k a, edge b i k → ¬down b a i → down b a k → k = a := by decide
lemma rootNot : ∀ b a, a ≠ 0 → ¬down b a 0 := by decide
lemma edgeBack : ∀ b i k, edge b i k → edge b k i := by decide
lemma edgeNe : ∀ b i, ¬edge b i i := by decide
lemma par : ∀ b k, valid b k → k ≠ 0 →
    ∃ i, valid b i ∧ i < k ∧ down b i k ∧ edge b i k := by decide
lemma parentUnique : ∀ b i k l, edge b i k → i < k → edge b l k →
    ¬down b k l → l = i := by decide
lemma edgeCmp : ∀ b i k, edge b i k → i < k ∨ k < i := by decide
end
end PC

/- A connected subgraph reaching a base vertex contains every edge on the path back from an included tree vertex. -/
namespace PC
open SimpleGraph Classical
noncomputable section
variable {V : Type}
structure Node (b : V → Bool) where
  base : V
  pos : I
  ok : valid (b base) pos

variable {b : V → Bool} {G : SimpleGraph V}
@[ext] lemma Node.eq {x y : Node b} (hb : x.base = y.base) (hi : x.pos = y.pos) : x = y := by
  cases x; cases y; simp_all
instance [Finite V] : Finite (Node b) := Finite.of_injective
  (fun x : Node b => (x.base,x.pos)) (fun _ _ e => Node.eq (congrArg Prod.fst e) (congrArg Prod.snd e))

def root (b : V → Bool) (x : V) : Node b := ⟨x,0,Or.inr (by decide)⟩
@[simp] lemma root_base (x : V) : (root b x).base = x := rfl
@[simp] lemma root_pos (x : V) : (root b x).pos = 0 := rfl
lemma atRoot (x : Node b) (h : x.pos = 0) : x = root b x.base := Node.eq rfl h

def host (G : SimpleGraph V) (b : V → Bool) : SimpleGraph (Node b) where
  Adj x y := (x.pos = 0 ∧ y.pos = 0 ∧ G.Adj x.base y.base) ∨
    (x.base = y.base ∧ edge (b x.base) x.pos y.pos)
  symm := by
    constructor
    rintro x y (⟨h,k,e⟩|⟨h,e⟩)
    · exact .inl ⟨k,h,e.symm⟩
    · exact .inr ⟨h.symm,by rw [← h]; exact edgeBack _ _ _ e⟩
  loopless := ⟨by
    rintro x (⟨_,_,e⟩|⟨_,e⟩)
    · exact e.ne rfl
    · exact edgeNe _ _ e⟩

variable {H : (host G b).Subgraph}
def rooted (H : (host G b).Subgraph) := H.Connected ∧ ∃ x, root b x ∈ H.verts

lemma forceEdge (hc : rooted H) (x y : Node b) (hy : y ∈ H.verts)
    (he : x.base = y.base) (hp : x.pos < y.pos)
    (ha : edge (b x.base) x.pos y.pos) : H.Adj x y := by
  obtain ⟨hc,r,hr⟩ := hc
  let P := fun z : Node b => ¬(z.base = y.base ∧ down (b y.base) y.pos z.pos)
  have hn : y.pos ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hp)
  have start : P (root b r) := fun e => rootNot _ _ hn e.2
  have last : ¬P y := fun e => e ⟨rfl,Or.inr (Or.inl rfl)⟩
  by_contra hne
  apply last
  refine spread hc P ?_ hr hy start
  rintro u v e hu ⟨hv,hvv⟩
  rcases e.adj_sub with ⟨_,h,_⟩|⟨h,h'⟩
  · rw [h] at hvv
    exact rootNot _ _ hn hvv
  · have hq := h.trans hv
    rw [hq] at h'
    have nh : ¬down (b y.base) y.pos u.pos := fun z => hu ⟨hq,z⟩
    have ev := cross _ _ _ _ h' nh hvv
    rw [ev] at h'
    rw [he] at ha
    have eu := parentUnique _ _ _ _ ha hp h' nh
    rw [Node.eq (hq.trans he.symm) eu,Node.eq hv ev] at e
    exact hne e

lemma descent (hc : rooted H) (x : Node b) (hx : x ∈ H.verts)
    (P : Node b → Prop) (hs : ∀ u v, H.Adj u v → P u → P v)
    (hp : P x) : P (root b x.base) := by
  induction n : x.pos.val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    subst n
    by_cases he : x.pos = 0
    · rwa [← atRoot x he]
    obtain ⟨i,hi,hl,_,ha⟩ := par _ _ x.ok he
    let y : Node b := ⟨x.base,i,hi⟩
    have hy := forceEdge hc y x hx rfl hl ha
    exact ih _ hl y hy.fst_mem (hs x y hy.symm hp) rfl

lemma present (hc : rooted H) (x : Node b) (hx : x ∈ H.verts) :
    root b x.base ∈ H.verts := descent hc x hx _ (fun _ _ e _ => e.snd_mem) hx

lemma internal (hc : rooted H) (x y : Node b) (hx : x ∈ H.verts) (hy : y ∈ H.verts)
    (he : x.base = y.base) (ha : edge (b x.base) x.pos y.pos) : H.Adj x y := by
  rcases edgeCmp _ _ _ ha with h|h
  · exact forceEdge hc x y hy he h ha
  · exact (forceEdge hc y x hx he.symm h (by rw [← he]; exact edgeBack _ _ _ ha)).symm
end
end PC

/- Project to the base and reconstruct from a choice of state at each included vertex. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type} {b : V → Bool} {G : SimpleGraph V} {H : (host G b).Subgraph}

def trunk (H : (host G b).Subgraph) : G.Subgraph where
  verts := {x | root b x ∈ H.verts}
  Adj x y := H.Adj (root b x) (root b y)
  adj_sub := by
    intro x y e
    rcases e.adj_sub with h | h
    · exact h.2.2
    · exact (edgeNe _ _ h.2).elim
  edge_vert := fun e => e.fst_mem
  symm := ⟨fun _ _ e => e.symm⟩

lemma trunkConn (hc : rooted H) : (trunk H).Connected := by
  refine joined hc.2 ?_
  intro P step x hx y hy hp
  exact spread hc.1 (fun z => P z.base) (by
    intro a c e ha
    rcases e.adj_sub with he|he
    · have hm := step a.base c.base
      exact hm (by show H.Adj _ _; rwa [← atRoot a he.1,← atRoot c he.2.1]) ha
    · exact he.1 ▸ ha) hx hy hp

def shape (H : (host G b).Subgraph) (x : V) :=
  univ.filter fun i => ∃ h : valid (b x) i, (⟨x,i,h⟩ : Node b) ∈ H.verts

lemma shapeDown (hc : rooted H) (x : V) (i : I) (hi : i ∈ shape H x)
    (k : I) (hk : down (b x) k i) : k ∈ shape H x := by
  induction n : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    subst n
    by_cases he : k = i
    · rwa [he]
    obtain ⟨hv,hm⟩ := (mem_filter.mp hi).2
    have hn : i ≠ 0 := fun e => rootNot _ _ (by rwa [e] at he) (e ▸ hk)
    obtain ⟨l,hl,hlt,_,ha⟩ := par _ _ hv hn
    have ht : ∀ b i k l, down b k i → k ≠ i → l < i → edge b l i → down b k l := by decide
    have hu := forceEdge hc ⟨x,l,hl⟩ ⟨x,i,hv⟩ hm rfl hlt ha
    exact ih _ hlt l (mem_filter.mpr ⟨mem_univ _,hl,hu.fst_mem⟩) (ht _ _ _ _ hk he hlt ha) rfl

lemma shapeCode (hc : rooted H) (x : V) (hx : x ∈ (trunk H).verts) :
    ∃ c, ∀ i, i ∈ shape H x ↔ has (b x) c i :=
  states _ _ (mem_filter.mpr ⟨mem_univ _,(root b x).ok,hx⟩)
    (fun _ hi => (mem_filter.mp hi).2.choose) (shapeDown hc x)

def fill (b : V → Bool) (K : G.Subgraph) (c : V → I) : (host G b).Subgraph where
  verts := {x | x.base ∈ K.verts ∧ has (b x.base) (c x.base) x.pos}
  Adj x y := (x.pos = 0 ∧ y.pos = 0 ∧ K.Adj x.base y.base) ∨
    (x.base = y.base ∧ edge (b x.base) x.pos y.pos ∧ x.base ∈ K.verts ∧
      has (b x.base) (c x.base) x.pos ∧ has (b y.base) (c y.base) y.pos)
  adj_sub := by
    rintro x y (⟨a,d,e⟩|⟨a,d,_⟩)
    · exact .inl ⟨a,d,e.adj_sub⟩
    · exact .inr ⟨a,d⟩
  edge_vert := by
    rintro x y (⟨a,d,e⟩|⟨a,d,f,g,_⟩)
    · exact ⟨e.fst_mem,a.symm ▸ hasRoot _ _⟩
    · exact ⟨f,g⟩
  symm := by
    constructor
    rintro x y (⟨a,d,e⟩|⟨a,d,f,g,h⟩)
    · exact .inl ⟨d,a,e.symm⟩
    · exact .inr ⟨a.symm,by rw [← a];exact edgeBack _ _ _ d,a ▸ f,h,g⟩

@[simp] lemma rootMem {K : G.Subgraph} {c : V → I} {x : V} :
    root b x ∈ (fill b K c).verts ↔ x ∈ K.verts := by
  change (_ ∧ has _ _ 0) ↔ _
  simp [hasRoot]

lemma fillSpread {K : G.Subgraph} {c : V → I} (x : Node b)
    (hx : x ∈ (fill b K c).verts) (P : Node b → Prop)
    (hs : ∀ u v, (fill b K c).Adj u v → P u → P v) :
    P (root b x.base) → P x := by
  induction n : x.pos.val using Nat.strong_induction_on generalizing x with
  | h n ih =>
    subst n
    by_cases he : x.pos = 0
    · rw [← atRoot x he]; exact id
    obtain ⟨i,hi,hl,hd,ha⟩ := par _ _ x.ok he
    let y : Node b := ⟨x.base,i,hi⟩
    have hy : y ∈ (fill b K c).verts := ⟨hx.1,hasDown _ _ _ _ hx.2 hd⟩
    exact fun p => hs y x (.inr ⟨rfl,ha,hx.1,hy.2,hx.2⟩) (ih _ hl y hy rfl p)

lemma fillConn (b : V → Bool) {K : G.Subgraph} (hc : K.Connected) (c : V → I) :
    (fill b K c).Connected := by
  obtain ⟨x,hx⟩ := hc.nonempty
  refine joined ⟨root b x,rootMem.mpr hx⟩ ?_
  intro P hs u hu v hv hp
  apply fillSpread v hv P hs
  have hrev : P (root b u.base) := by
    by_contra hn
    exact fillSpread u hu (fun x => ¬P x) (fun a d e h g => h (hs _ _ e.symm g)) hn hp
  exact spread hc (fun z => P (root b z)) (fun _ _ e => hs _ _ (.inl ⟨rfl,rfl,e⟩))
    hu.1 hv.1 hrev
end
end PC

/- The reconstruction retains the actual edges, including all choices in cycles. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type} {b : V → Bool} {G : SimpleGraph V} {H : (host G b).Subgraph}

lemma coreFill (b : V → Bool) (K : G.Subgraph) (c : V → I) :
    trunk (fill b K c) = K := by
  apply Subgraph.ext
  · ext x; exact rootMem
  · funext x y
    apply propext
    change (0 = (0:I) ∧ 0 = (0:I) ∧ K.Adj x y ∨
      x = y ∧ edge (b x) 0 0 ∧ _) ↔ _
    simp [edgeNe]

lemma shapeFill (b : V → Bool) (K : G.Subgraph) (c : V → I) (x : V) (hx : x ∈ K.verts) (i : I) :
    i ∈ shape (fill b K c) x ↔ has (b x) (c x) i := by
  constructor
  · intro h
    obtain ⟨_,hv⟩ := (mem_filter.mp h).2
    exact hv.2
  · exact fun h => mem_filter.mpr ⟨mem_univ _,hasValid _ _ _ h,hx,h⟩

lemma recover (hc : rooted H) : ∃ c : V → I, (∀ v, v ∉ (trunk H).verts → c v = 0) ∧
    fill b (trunk H) c = H := by
  let c := fun v => if h : v ∈ (trunk H).verts then (shapeCode hc v h).choose else 0
  have hm (x : Node b) : x ∈ (fill b (trunk H) c).verts ↔ x ∈ H.verts := by
    have eq (h : x.base ∈ (trunk H).verts) :
        has (b x.base) (c x.base) x.pos ↔ x.pos ∈ shape H x.base := by
      rw [show c x.base = _ from dite_eq_left h]
      exact ((shapeCode hc _ h).choose_spec x.pos).symm
    constructor
    · intro hx
      obtain ⟨_,he⟩ := (mem_filter.mp ((eq hx.1).mp hx.2)).2
      exact he
    · intro hx
      have hr : x.base ∈ (trunk H).verts := present hc x hx
      exact ⟨hr,(eq hr).mpr (mem_filter.mpr ⟨mem_univ _,x.ok,hx⟩)⟩
  refine ⟨c,fun v hv => by simp [c,hv],?_⟩
  apply Subgraph.ext
  · exact Set.ext hm
  · funext x y
    apply propext
    constructor
    · intro e
      have hx := (hm x).mp e.fst_mem
      have hy := (hm y).mp e.snd_mem
      rcases e with ⟨a,d,k⟩|⟨a,d,_⟩
      · change H.Adj (root b x.base) (root b y.base) at k
        rwa [← atRoot x a,← atRoot y d] at k
      · exact internal hc x y hx hy a d
    · intro e
      have hx := (hm x).mpr e.fst_mem
      have hy := (hm y).mpr e.snd_mem
      rcases e.adj_sub with ⟨a,d,k⟩|⟨a,d⟩
      · refine .inl ⟨a,d,?_⟩
        show H.Adj (root b x.base) (root b y.base)
        rwa [← atRoot x a,← atRoot y d]
      · exact .inr ⟨a,d,hx.1,hx.2,hy.2⟩

lemma pairRooted (x y : Node b) (hxy : x.pos = 0 ∨ x.base ≠ y.base)
    (hc : H.Connected) (hx : x ∈ H.verts) (hy : y ∈ H.verts) : rooted H := by
  refine ⟨hc,?_⟩
  by_contra! hn
  rcases hxy with h|h
  · exact hn x.base (by rwa [← atRoot x h])
  · apply h
    refine spread hc (fun z => x.base = z.base) ?_ hx hy rfl
    intro u v e hu
    rcases e.adj_sub with he|he
    · exact (hn u.base (by rw [← atRoot u he.1]; exact e.fst_mem)).elim
    · exact hu.trans he.1

lemma hostConnected (b : V → Bool) (hg : G.Connected) : (host G b).Connected := by
  let K := SimpleGraph.toSubgraph (G:=G) G le_rfl
  let c := fun v => if b v then (3:I) else 3
  have hc := fillConn b (SimpleGraph.Connected.toSubgraph (G:=G) le_rfl hg) c
  have full (z : Node b) : z ∈ (fill b K c).verts := by
    have eq : ∀ (a : Bool) (i : I), valid a i → has a 3 i := by decide
    exact ⟨trivial,by simpa [c] using eq _ _ z.ok⟩
  exact hc.coe.map (fill b K c).hom (fun z => ⟨⟨z,full z⟩,rfl⟩)
end
end PC

/- Each prescribed endpoint restricts its local state to a fraction mult / 4. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type} {b : V → Bool} {G : SimpleGraph V}

def mult (a : Bool) (i : I) := (univ.filter fun c => has a c i).card
lemma mult0 : ∀ a, mult a 0 = 4 := by decide
lemma multRange : ∀ a i, valid a i → 1 ≤ mult a i ∧ mult a i ≤ 4 ∧
    (i ≠ 0 → mult a i ≤ 3) ∧ (a = false → 2 ≤ mult a i) := by decide

def choices (K : G.Subgraph) (x y : Node b) (v : V) : Finset I :=
  if v ∈ K.verts then
    univ.filter fun c => (v = x.base → has (b x.base) c x.pos) ∧
      (v = y.base → has (b y.base) c y.pos)
  else {0}

lemma allowed [Fintype V] {K : G.Subgraph} {x y : Node b} (hx : x.base ∈ K.verts)
    (hy : y.base ∈ K.verts) (c : V → I) :
    c ∈ Fintype.piFinset (choices K x y) ↔
      (∀ v, v ∉ K.verts → c v = 0) ∧ x ∈ (fill b K c).verts ∧ y ∈ (fill b K c).verts := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun v hv => by simpa [choices,hv] using h v,⟨hx,?_⟩,⟨hy,?_⟩⟩
    · have hu := h x.base
      rw [choices,ite_eq_left hx] at hu
      exact (mem_filter.mp hu).2.1 rfl
    · have hu := h y.base
      rw [choices,ite_eq_left hy] at hu
      exact (mem_filter.mp hu).2.2 rfl
  · rintro ⟨h,h1,h2⟩ v
    unfold choices
    split
    · exact mem_filter.mpr ⟨mem_univ _,fun e => by rw [e]; exact h1.2,fun e => by rw [e];exact h2.2⟩
    · rename_i hv; simp [h v hv]

def wt (K : G.Subgraph) : ℕ := 4 ^ Nat.card K.verts
variable [Fintype V]
lemma choiceCount {K : G.Subgraph} {x y : Node b} (hx : x.base ∈ K.verts)
    (hy : y.base ∈ K.verts) (hp : x.pos = 0 ∨ x.base ≠ y.base) :
    16 * (Fintype.piFinset (choices K x y)).card =
    wt K * mult (b x.base) x.pos * mult (b y.base) y.pos := by
  let f (z : Node b) (v : V) := if v = z.base then mult (b z.base) z.pos else 1
  let g (v : V) := if v ∈ K.verts then 4 else 1
  have localEq (v : V) :
      (if v = x.base then 4 else 1) * (if v = y.base then 4 else 1) *
      (choices K x y v).card = g v * f x v * f y v := by
    by_cases h1 : v = x.base
    · subst v
      by_cases he : x.base = y.base
      · have hh := hp.resolve_right (not_not.mpr he)
        simp [choices,he,hy,hh,hasRoot,f,g,mult]
      · simp [choices,hx,he,f,g,mult]
    · by_cases h2 : v = y.base
      · subst v; simp [choices,hy,h1,f,g,mult]
      · by_cases hv : v ∈ K.verts <;> simp [choices,hv,h1,h2,f,g]
  have hprod := prod_congr (s₁:=univ) rfl (fun v _ => localEq v)
  have fg : ∏ v, g v = wt K := by
    unfold g wt
    rw [← prod_filter,prod_const,← Fintype.card_subtype,Nat.card_eq_fintype_card]
  have ff (z : Node b) : ∏ v, f z v = mult (b z.base) z.pos := by simp [f]
  rw [Fintype.card_piFinset]
  simp only [prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,fg,ff] at hprod
  exact hprod
end
end PC

/- Count each fiber over the projection to the base graph. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V : Type} {b : V → Bool} {G : SimpleGraph V}

def count (G : SimpleGraph V) (a d : V) : ℕ :=
  Nat.card {K : G.Subgraph // K.Connected ∧ a ∈ K.verts ∧ d ∈ K.verts}
variable [Fintype V]
local instance : Fintype (Node b) := Fintype.ofFinite _
def hits (G : SimpleGraph V) (a d : V) :=
  univ.filter fun K : G.Subgraph => K.Connected ∧ a ∈ K.verts ∧ d ∈ K.verts
def pair (G : SimpleGraph V) (a d : V) := ∑ K ∈ hits G a d, wt K

lemma inHits {a d : V} {K : G.Subgraph} :
    K ∈ hits G a d ↔ K.Connected ∧ a ∈ K.verts ∧ d ∈ K.verts := by simp [hits]

lemma fiber (x y : Node b) (hp : x.pos = 0 ∨ x.base ≠ y.base)
    (K : G.Subgraph) (hk : K ∈ hits G x.base y.base) :
    ((hits (host G b) x y).filter (fun H => trunk H = K)).card =
    (Fintype.piFinset (choices K x y)).card := by
  obtain ⟨hc,hx,hy⟩ := inHits.mp hk
  symm
  apply card_bij (fun c _ => fill b K c)
  · intro c hm
    obtain ⟨_,h1,h2⟩ := (allowed hx hy c).mp hm
    exact mem_filter.mpr ⟨inHits.mpr ⟨fillConn _ hc _,h1,h2⟩,coreFill _ _ _⟩
  · intro c hm d hd he
    funext v
    by_cases hv : v ∈ K.verts
    · apply uniqueState (b v)
      intro i
      rw [← shapeFill b K c v hv,← shapeFill b K d v hv,he]
    · rw [((allowed hx hy c).mp hm).1 v hv,((allowed hx hy d).mp hd).1 v hv]
  · intro H hh
    obtain ⟨hm,rfl⟩ := mem_filter.mp hh
    obtain ⟨h0,h1,h2⟩ := inHits.mp hm
    obtain ⟨c,hc',he⟩ := recover (pairRooted x y hp h0 h1 h2)
    exact ⟨c,(allowed hx hy c).mpr ⟨hc',he.symm ▸ h1,he.symm ▸ h2⟩,he⟩

lemma formula (G : SimpleGraph V) (x y : Node b) (hp : x.pos = 0 ∨ x.base ≠ y.base) :
    16 * count (host G b) x y = pair G x.base y.base * mult (b x.base) x.pos * mult (b y.base) y.pos := by
  have he : count (host G b) x y = (hits (host G b) x y).card := by
    unfold count hits
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have maps : Set.MapsTo (trunk (G:=G) (b:=b)) (hits (host G b) x y : Set (host G b).Subgraph) (hits G x.base y.base : Set G.Subgraph) := by
    intro H hh
    obtain ⟨hc,hx,hy⟩ := inHits.mp hh
    have hr := pairRooted x y hp hc hx hy
    exact inHits.mpr ⟨trunkConn hr,present hr x hx,present hr y hy⟩
  rw [he,card_eq_sum_card_fiberwise maps,pair,mul_sum,sum_mul,sum_mul]
  refine sum_congr rfl ?_
  intro K hk
  rw [fiber x y hp K hk]
  exact choiceCount (inHits.mp hk).2.1 (inHits.mp hk).2.2 hp
end
end PC

/- Abstract sufficient conditions on the weighted counts and the probes. -/
namespace PC
open SimpleGraph Classical Finset
noncomputable section
variable {V A : Type} [Fintype A] {G : SimpleGraph V} {K : SimpleGraph A}

def ecc (K : SimpleGraph A) (x : A) := sInf (Set.range (count K x))
def Core (K : SimpleGraph A) := {x : A | ∀ y, ecc K y ≤ ecc K x}
omit [Fintype A] in
lemma eccLe (x y : A) : ecc K x ≤ count K x y := Nat.sInf_le ⟨y,rfl⟩

structure Select (K : SimpleGraph A) (X : Set A) (b : A → Bool) (m : ℕ) : Prop where
  pos : 0 < m
  half : ∀ x y, m ≤ 2 * pair K x y
  good : ∀ x ∈ X, ∀ y, b y = true → m ≤ pair K x y
  witness : ∀ x, ∃ y, b y = true ∧ x ≠ y ∧ pair K x y ≤ m ∧ (x ∉ X → pair K x y < m)

variable {X : Set A} {b : A → Bool} {m : ℕ} (s : Select K X b m)
include s
lemma high (x : A) (hx : x ∈ X) : m ≤ 4 * ecc (host K b) (root b x) := by
  let r := root b x
  have h (y : Node b) : m ≤ 4 * count (host K b) r y := by
    have h1 := formula K r y (.inl rfl)
    simp only [r,root_base,root_pos,mult0] at h1 ⊢
    rw [mul_comm (pair K x y.base) 4,mul_assoc 4] at h1
    have hr := multRange _ _ y.ok
    have hh := s.half x y.base
    cases he : b y.base
    · have hl := Nat.mul_le_mul_left (pair K x y.base) (hr.2.2.2 he)
      omega
    · have hg := s.good x hx y.base he
      have hl := Nat.mul_le_mul_left (pair K x y.base) hr.1
      omega
  obtain ⟨y,hy⟩ := Nat.sInf_mem (show (Set.range (count (host K b) r)).Nonempty from ⟨_,r,rfl⟩)
  change m ≤ 4 * sInf (Set.range (count (host K b) r))
  rw [← hy]
  exact h y

lemma upper (z : Node b) :
    4 * ecc (host K b) z ≤ m ∧
      (m ≤ 4 * ecc (host K b) z → z.pos = 0 ∧ z.base ∈ X) := by
  obtain ⟨y,hy,hn,hl,hs⟩ := s.witness z.base
  let tip : Node b := ⟨y,3,Or.inl hy⟩
  have hf := formula K z tip (.inr hn)
  have ht : mult (b tip.base) tip.pos = 1 := by change mult (b y) 3 = 1; rw [hy];decide
  rw [ht,mul_one] at hf
  change 16 * count (host K b) z tip = pair K z.base y * mult (b z.base) z.pos at hf
  have he := eccLe (K:=host K b) z tip
  have hr := multRange _ _ z.ok
  have hu := Nat.mul_le_mul_left (pair K z.base y) hr.2.1
  refine ⟨by omega,fun hm => ⟨?_,?_⟩⟩
  · by_contra h
    have := Nat.mul_le_mul_left (pair K z.base y) (hr.2.2.1 h)
    have := s.pos
    omega
  · by_contra h
    specialize hs h
    omega

lemma realize (hg : K.Connected) (f : V ↪ A) (hs : X = Set.range f)
    (hf : ∀ u v, K.Adj (f u) (f v) ↔ G.Adj u v) [Nonempty V] :
    (host K b).Connected ∧ Nonempty (SimpleGraph.Iso G ((host K b).induce (Core (host K b)))) := by
  have mx (v : V) := high s (f v) (by rw [hs];exact ⟨v,rfl⟩)
  let g : V → Core (host K b) := fun v => ⟨root b (f v),fun y => by
    have := (upper s y).1
    have := mx v
    omega⟩
  have bij : Function.Bijective g := by
    constructor
    · intro u v e
      exact f.injective (congrArg (fun z : Core (host K b) => z.val.base) e)
    · intro z
      obtain ⟨v⟩ := ‹Nonempty V›
      have he := z.property (root b (f v))
      obtain ⟨h0,hx⟩ := (upper s z.val).2 ((mx v).trans (Nat.mul_le_mul_left 4 he))
      rw [hs] at hx
      obtain ⟨u,hu⟩ := hx
      exact ⟨u,Subtype.ext (Node.eq hu h0.symm)⟩
  refine ⟨hostConnected b hg,⟨⟨Equiv.ofBijective g bij,?_⟩⟩⟩
  intro u v
  change (host K b).Adj (root b (f u)) (root b (f v)) ↔ G.Adj u v
  simp [host,edgeNe,hf]
end
end PC
