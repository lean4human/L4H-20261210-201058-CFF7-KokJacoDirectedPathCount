import Mathlib

/- The endpoint and path definitions follow Trureturing's Lean formulation. -/

/-- Append the right endpoint for the next positive label. -/
def KokJacoDirectedPathCount.extendEndpoints (table : Array ℕ) (n : ℕ) : Array ℕ :=
  let indegree := ((Finset.range n).filter fun i => 1 ≤ i ∧ n ≤ table[i]!).card
  table.push (2 * n - indegree)

/-- The table of right endpoints, with an unused entry at zero. -/
def KokJacoDirectedPathCount.endpointTable : ℕ → Array ℕ
  | 0 => List.toArray [0]
  | n + 1 => KokJacoDirectedPathCount.extendEndpoints
      (KokJacoDirectedPathCount.endpointTable n) (n + 1)

/-- The right endpoint of the arcs leaving the vertex with label n. -/
def KokJacoDirectedPathCount.jacoRight (n : ℕ) : ℕ :=
  (KokJacoDirectedPathCount.endpointTable n).back!

/-- The infinite order-one Jaco digraph on positive labels. -/
def KokJacoDirectedPathCount.directed : Quiver ℕ+ where
  Hom a b := PLift (a.val < b.val ∧ b.val ≤ KokJacoDirectedPathCount.jacoRight a.val)

/-- Directed paths whose vertices all belong to the truncation at r. -/
def KokJacoDirectedPathCount.TruncatedPath (r : ℕ) (a b : ℕ+) :=
  letI : Quiver ℕ+ := KokJacoDirectedPathCount.directed
  {p : Quiver.Path a b // ∀ v ∈ p.vertices, v.val ≤ r}

/-- Directed paths from 1 with minimum edge length in the target's truncation. -/
def KokJacoDirectedPathCount.Shortest (n : ℕ+) :=
  letI : Quiver ℕ+ := KokJacoDirectedPathCount.directed
  {p : KokJacoDirectedPathCount.TruncatedPath n.val 1 n //
    ∀ q : KokJacoDirectedPathCount.TruncatedPath n.val 1 n, p.val.length ≤ q.val.length}

noncomputable def KokJacoDirectedPathCount.psi (n : ℕ) : ℕ :=
  if hn : 0 < n then Nat.card (KokJacoDirectedPathCount.Shortest ⟨n, hn⟩) else 0

/-- The outdegree in the infinite Jaco digraph. -/
def KokJacoDirectedPathCount.outdegree (n : ℕ) : ℕ :=
  KokJacoDirectedPathCount.jacoRight n - n

/-- Kok et al., Proposition 4.4. -/
def wishpool_target_prop : Prop :=
  let outdegree := KokJacoDirectedPathCount.outdegree
  let psi := KokJacoDirectedPathCount.psi
  ∀ k : ℕ, 7 ≤ k → ∀ i : ℕ, Nat.fib i < k → k ≤ Nat.fib (i + 1) →
    ((outdegree (k - 1) ≠ outdegree k ∧ outdegree k ≠ outdegree (k + 1)) ↔
      (psi (k - 1) ≠ psi k ∧ psi k ≠ psi (k + 1)))
