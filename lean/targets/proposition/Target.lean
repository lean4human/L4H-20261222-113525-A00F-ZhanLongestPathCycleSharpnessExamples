import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-- A finite simple graph is `k`-connected when it has more than `k` vertices and stays
connected after deleting any set of fewer than `k` vertices. -/
def ZhanLongest.IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((↑S : Set V)ᶜ)).Connected

/-- A detour is a path whose length is maximum among all paths of the graph. -/
def ZhanLongest.IsDetour {V : Type} {G : SimpleGraph V} {a b : V} (P : G.Walk a b) : Prop :=
  P.IsPath ∧ ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P.length

/-- A cummerbund is a cycle whose length is maximum among all cycles of the graph. -/
def ZhanLongest.IsCummerbund {V : Type} {G : SimpleGraph V} {v : V} (C : G.Walk v v) : Prop :=
  C.IsCycle ∧ ∀ (u : V) (D : G.Walk u u), D.IsCycle → D.length ≤ C.length

/-- The claims of the sharpness construction for a graph on the parts `A = Fin k` and
`B = Fin (2 * k + 1)`: connectivity exactly `k`, every detour and every cummerbund has
length `2 * k` and contains all of `A`, and some detour and some cummerbund share
exactly the vertices of `A`. -/
def ZhanLongest.SharpFor (k : ℕ) (H : SimpleGraph (Fin k ⊕ Fin (2 * k + 1))) : Prop :=
  ZhanLongest.IsKConnected H k ∧ ¬ ZhanLongest.IsKConnected H (k + 1) ∧
  (∀ (a b : Fin k ⊕ Fin (2 * k + 1)) (P : H.Walk a b), ZhanLongest.IsDetour P →
    P.length = 2 * k ∧ ∀ x : Fin k, Sum.inl x ∈ P.support) ∧
  (∀ (v : Fin k ⊕ Fin (2 * k + 1)) (C : H.Walk v v), ZhanLongest.IsCummerbund C →
    C.length = 2 * k ∧ ∀ x : Fin k, Sum.inl x ∈ C.support) ∧
  ∃ (a b v : Fin k ⊕ Fin (2 * k + 1)) (P : H.Walk a b) (C : H.Walk v v),
    ZhanLongest.IsDetour P ∧ ZhanLongest.IsCummerbund C ∧
      P.support.toFinset ∩ C.support.toFinset = Finset.univ.image Sum.inl

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, ∀ hk : 2 ≤ k,
    ZhanLongest.SharpFor k (completeBipartiteGraph (Fin k) (Fin (2 * k + 1))) ∧
    ZhanLongest.SharpFor k (completeBipartiteGraph (Fin k) (Fin (2 * k + 1)) ⊔
      SimpleGraph.edge (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩)) ∧
    ¬ (completeBipartiteGraph (Fin k) (Fin (2 * k + 1)) ⊔
      SimpleGraph.edge (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩)).Colorable 2
