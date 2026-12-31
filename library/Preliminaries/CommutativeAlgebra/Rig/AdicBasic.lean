/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Rig/AdicBasic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Algebra.AdicTopology.Continuous

/-!
# Continuity for adic topologies

`continuous_adic_of_map_le`: a ring map `f : R → S` with `f(I) ⊆ J` is continuous for the `I`-adic
and the `J`-adic topology.
-/

@[expose] public section

namespace Rig

/-- A ring homomorphism taking a power of `I` into `J` is continuous for the adic topologies. -/
lemma continuous_adic_of_map_le {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R)
    (J : Ideal S) (f : R →+* S) (h : I.map f ≤ J) :
    @Continuous R S I.adicTopology J.adicTopology f :=
  (_root_.RingHom.continuous_adic_iff f I J).mpr
    ⟨1, le_rfl, fun x hx ↦ h (Ideal.mem_map_of_mem f (by simpa using hx))⟩

end Rig
