/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedFibreBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange

/-!
# Boundedness below of derived base changes

Boundedness below of an object of `D(R)` is preserved by derived extension of scalars along a
flat ring map and reflected along a faithfully flat one, and it is unchanged by restriction of
scalars. Consequently the derived fibre `K ⊗^L_R L` along a ring map `R → L` to a field is bounded
below exactly when the derived fibre `K ⊗^L_R κ(p)` at the kernel `p` is, and for a flat
`R`-algebra `A`, a pushout `A' = A ⊗_R L` and `K ∈ D(A)`, the object `K ⊗^L_A A'` is bounded below
exactly when `K ⊗^L_R L` is (Stacks 065Z for Tor independent squares).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace CochainComplex.DerivedExtensionScalars

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Derived extension of scalars along a flat ring map preserves boundedness below. -/
theorem isGE_totalDerivedExtensionScalars_obj_of_flat (f : R →+* S) (hf : f.Flat)
    (K : DerivedCategory (ModuleCat.{u} R)) (a : ℤ) (hK : K.IsGE a) :
    ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K).IsGE a := by
  let := f.toAlgebra
  refine (DerivedCategory.isGE_iff _ a).2 fun i hi => ?_
  refine IsZero.of_iso ?_ (derivedExtensionScalarsHomologyIso.{u, u, u} f hf K i)
  have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) :=
    ModuleCat.subsingleton_of_isZero ((DerivedCategory.isGE_iff K a).1 hK i hi)
  change IsZero (ModuleCat.of S (TensorProduct R S
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K)))
  exact ModuleCat.isZero_of_subsingleton _

end CochainComplex.DerivedExtensionScalars

end
