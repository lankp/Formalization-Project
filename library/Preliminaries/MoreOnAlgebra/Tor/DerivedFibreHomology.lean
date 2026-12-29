/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedFibreHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedFibreBoundedBelow

/-!
# Vanishing of the cohomology of derived base changes, degree by degree

Degreewise forms of the statements of `Preliminaries.MoreOnAlgebra.Tor.DerivedFibreBoundedBelow`:
the
`i`-th cohomology of an object of `D(R)` is unchanged by restriction of scalars; the `i`-th
cohomology of the derived fibre `K ⊗^L_R L` along a ring map `R → L` to a field vanishes exactly
when that of `K ⊗^L_R κ(p)` does, `p` the kernel; and for a flat `R`-algebra `A`, a pushout
`A' = A ⊗_R R'` and `K ∈ D(A)`, the `i`-th cohomology of `K ⊗^L_A A'` vanishes exactly when that
of `K ⊗^L_R R'` does (Stacks 065Z for Tor independent squares).

## Main results

In the namespace `CochainComplex.DerivedExtensionScalars`:

* `isZero_homology_totalDerivedExtensionScalars_iff_residueField`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace CochainComplex.DerivedExtensionScalars

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Derived extension of scalars along a faithfully flat ring map detects vanishing of the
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

/-- **The derived fibre along a map to a field is read at the kernel, degree by degree.** For a
ring map `φ : R → L` to a field and `M ∈ D(R)`, the `i`-th cohomology of `M ⊗^L_R L` vanishes
exactly when that of `M ⊗^L_R κ(p)` does, for `p = ker φ`. -/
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
    obtain ⟨b, hb⟩ := hL.mul_inv_cancel fun h => hr (RingHom.mem_ker.2 h)
    exact IsUnit.of_mul_eq_one b hb
  let g := Ideal.ResidueField.lift (RingHom.ker φ) φ le_rfl hunit
  have hφ : φ = g.comp (algebraMap R (RingHom.ker φ).ResidueField) :=
    RingHom.ext fun r => (Ideal.ResidueField.lift_algebraMap _ φ le_rfl hunit r).symm
  let := g.toAlgebra
  have hff : g.FaithfullyFlat := (inferInstance : Module.FaithfullyFlat _ L)
  conv_lhs => rw [hφ]
  exact (Iso.isZero_iff ((DerivedCategory.homologyFunctor _ i).mapIso
      ((totalDerivedExtensionScalarsComp.{u, u} (algebraMap R (RingHom.ker φ).ResidueField)
        g).app M))).symm.trans
    (isZero_homology_totalDerivedExtensionScalars_obj_iff_of_faithfullyFlat g hff _ i)

end CochainComplex.DerivedExtensionScalars

end
