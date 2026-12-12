-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoDirectedPathCount

open D5.S0.Certificates
open D5.S3.ConceptDynamics.GraphColoring

private theorem endpointTable_eq (n : ℕ) :
    KokJacoDirectedPathCount.endpointTable n =
      JacoExponentialDominationRefutation.endpointTable n := by
  induction n with
  | zero =>
      change List.toArray [0] = (#[0] : Array ℕ)
      decide +kernel
  | succ n ih =>
      simp only [KokJacoDirectedPathCount.endpointTable,
        JacoExponentialDominationRefutation.endpointTable, ih] <;> rfl

private theorem jacoRight_eq (n : ℕ) :
    KokJacoDirectedPathCount.jacoRight n = JacoExponentialDominationRefutation.jacoRight n := by
  unfold KokJacoDirectedPathCount.jacoRight JacoExponentialDominationRefutation.jacoRight
  rw [endpointTable_eq n]

private theorem directed_eq :
    KokJacoDirectedPathCount.directed = JacoDirectedPathCount.directed := by
  unfold KokJacoDirectedPathCount.directed JacoDirectedPathCount.directed
  simp only [jacoRight_eq]

-- Both definitions use the same shortest-path subtype once the graph is fixed.
private def shortestPaths (graph : Quiver ℕ+) (n : ℕ+) :=
  letI : Quiver ℕ+ := graph
  let paths := {p : Quiver.Path 1 n // ∀ v ∈ p.vertices, v.val ≤ n.val}
  {p : paths // ∀ q : paths, p.val.length ≤ q.val.length}

private theorem shortest_eq (n : ℕ+) :
    KokJacoDirectedPathCount.Shortest n = JacoDirectedPathCount.Shortest n := by
  change shortestPaths KokJacoDirectedPathCount.directed n =
    shortestPaths JacoDirectedPathCount.directed n
  exact congrArg (fun graph => shortestPaths graph n) directed_eq

private theorem psi_eq (n : ℕ) :
    KokJacoDirectedPathCount.psi n = JacoDirectedPathCount.psi n := by
  simp only [KokJacoDirectedPathCount.psi, JacoDirectedPathCount.psi, shortest_eq]

private theorem outdegree_eq (n : ℕ) :
    KokJacoDirectedPathCount.outdegree n = JacoDirectedPathCount.outdegree n := by
  simp only [KokJacoDirectedPathCount.outdegree, JacoDirectedPathCount.outdegree, jacoRight_eq]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, JacoDirectedPathCount.claim, outdegree_eq, psi_eq]
    using JacoDirectedPathCount.result
