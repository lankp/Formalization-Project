/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedFibreBoundedBelow.lean
StacksFrontier/Homology/Tor/DerivedFibreHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange

/-!
# The cohomology of derived base changes

Derived extension of scalars along a flat ring map preserves boundedness below, and along a
faithfully flat one it detects the vanishing of a cohomology module. So the cohomology of the
derived fibre `K ⊗ᴸ_R L` along a ring map from `R` to a field `L` vanishes in the degrees where that
of `K ⊗ᴸ_R κ(p)` does, `p` being the kernel.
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
  refine (DerivedCategory.isGE_iff _ a).2 fun i hi ↦ ?_
  refine IsZero.of_iso ?_ (derivedExtensionScalarsHomologyIso.{u, u, u} f hf K i)
  have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) :=
    ModuleCat.subsingleton_of_isZero ((DerivedCategory.isGE_iff K a).1 hK i hi)
  change IsZero (ModuleCat.of S (TensorProduct R S
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K)))
  exact ModuleCat.isZero_of_subsingleton _

/-- Derived extension of scalars along a faithfully flat ring map detects the vanishing of the
cohomology in a given degree. -/
theorem isZero_homology_totalDerivedExtensionScalars_obj_iff_of_faithfullyFlat (f : R →+* S)
    (hf : f.FaithfullyFlat) (K : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) := by
  let := f.toAlgebra
  have : Module.FaithfullyFlat R S := hf
  refine (Iso.isZero_iff (derivedExtensionScalarsHomologyIso.{u, u, u} f hf.flat K i)).trans ?_
  change IsZero (ModuleCat.of S (TensorProduct R S
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K))) ↔ _
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R S

/-- Let `φ : R → L` be a ring map to a field, with kernel `p`, and `M ∈ D(R)`. The `i`-th cohomology
of `M ⊗ᴸ_R L` vanishes if and only if that of `M ⊗ᴸ_R κ(p)` does. -/
theorem isZero_homology_totalDerivedExtensionScalars_iff_residueField {L : Type u} [CommRing L]
    (hL : IsField L) (φ : R →+* L) (M : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    haveI := hL.isDomain
    haveI := RingHom.ker_isPrime φ
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} L) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj M)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (RingHom.ker φ).ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap R (RingHom.ker φ).ResidueField)).functor.obj M)) := by
  have := hL.isDomain
  have := RingHom.ker_isPrime φ
  have : Nontrivial L := ⟨hL.exists_pair_ne⟩
  have hunit : (RingHom.ker φ).primeCompl ≤ Submonoid.comap φ (IsUnit.submonoid L) := by
    intro r hr
    obtain ⟨b, hb⟩ := hL.mul_inv_cancel fun h ↦ hr (RingHom.mem_ker.2 h)
    exact IsUnit.of_mul_eq_one b hb
  let g := Ideal.ResidueField.lift (RingHom.ker φ) φ le_rfl hunit
  have hφ : φ = g.comp (algebraMap R (RingHom.ker φ).ResidueField) :=
    RingHom.ext fun r ↦ (Ideal.ResidueField.lift_algebraMap _ φ le_rfl hunit r).symm
  let := g.toAlgebra
  have hff : g.FaithfullyFlat := (inferInstance : Module.FaithfullyFlat _ L)
  conv_lhs => rw [hφ]
  exact (Iso.isZero_iff ((DerivedCategory.homologyFunctor _ i).mapIso
      ((totalDerivedExtensionScalarsComp.{u, u} (algebraMap R (RingHom.ker φ).ResidueField)
        g).app M))).symm.trans
    (isZero_homology_totalDerivedExtensionScalars_obj_iff_of_faithfullyFlat g hff _ i)

end CochainComplex.DerivedExtensionScalars
