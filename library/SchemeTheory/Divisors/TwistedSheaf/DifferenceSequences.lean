/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/DifferenceSequences.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.Divisors.IdealTimesModule
public import SchemeTheory.Divisors.TwistedSheaf.NowhereDenseDrop

/-!
# Two exact sequences for a twist

## Main results

* `AlgebraicGeometry.exists_differenceSequences_of_supp_eq_univ`: let `𝒢` be a coherent sheaf of
  full support without embedded associated points on a locally Noetherian scheme without embedded
  points, and `𝓛` an invertible sheaf. A coherent sheaf embeds in `𝒢` and in `𝒢 ⊗ 𝓛` with cokernels
  whose supports are nowhere dense.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 02P2](https://stacks.math.columbia.edu/tag/02P2)
* [Stacks Project, Tag 02OZ](https://stacks.math.columbia.edu/tag/02OZ)
* [Stacks Project, Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules.Invertible (tensorProduct)

universe u

namespace AlgebraicGeometry

/-- The tensor product `DCAG.SheafOfModules.Invertible.tensorProduct`, as an object of `X.Modules`.
-/
private noncomputable abbrev tensorModulesDecl (X : Scheme.{u}) (F L : X.Modules) : X.Modules :=
  tensorProduct X.sheaf.obj X.ringCatSheaf.property F L

/-- The product `ℐ𝒢` of the ideal of denominators of a meromorphic section of an invertible module
and a coherent sheaf `𝒢` is coherent. -/
private theorem isCoherent_denominatorIdealTimesModule {X : Scheme.{u}} [IsLocallyNoetherian X]
    {L G : _root_.SheafOfModules.{u} X.ringCatSheaf}
    (hLinv : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hG : G.IsCoherent) (s : MeromorphicSection X.sheaf L) :
    (denominatorIdealTimesModule X L G s).IsCoherent := by
  have hGq : G.IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent (X := X) G).1
  have htq : (tensorModulesDecl X (denominatorIdeal X L s) G).IsQuasicoherent :=
    @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace _ _
      (denominatorIdeal_isQuasicoherent X L s hLinv) hGq
  have hcoker : (cokernel (denominatorIdealAction X L G s)).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel
      (M := tensorModulesDecl X (denominatorIdeal X L s) G) (N := G)
      (denominatorIdealAction X L G s)
  have hPq : (denominatorIdealTimesModule X L G s).IsQuasicoherent :=
    @DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel X G _
      (cokernel.π (denominatorIdealAction X L G s)) hGq hcoker
  exact @DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono X _ G
    (denominatorIdealTimesModule X L G s) hG hPq
    (denominatorIdealTimesModuleι X L G s) (denominatorIdealTimesModuleι_mono X L G s)

/-- For a coherent sheaf `𝒢` of full positive-dimensional support without embedded associated points
and a regular meromorphic section of an invertible module `𝓛`, there are two short exact sequences
of coherent sheaves with a common first term, with `𝒢` and `𝒢 ⊗ 𝓛` in the middle and with third
terms of smaller support dimension ([Stacks, Tag 0BEM]). -/
private theorem exists_differenceSequences_core (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : _root_.SheafOfModules.{u} X.ringCatSheaf)
    (hLinv : DCAG.SheafOfModules.IsInvertible X.sheaf.obj
      X.ringCatSheaf.property L)
    (G : _root_.SheafOfModules.{u} X.ringCatSheaf) (hG : SheafOfModules.IsCoherent G)
    (hG0 : natDimSupp G ≠ 0)
    (hemb : HasNoEmbeddedAssociatedPoints G)
    (hsupp : SheafOfModules.supp G = Set.univ)
    (s : MeromorphicSection X.sheaf L) (hs : IsRegularMeromorphicSection X.sheaf L s) :
    ∃ S T : ShortComplex (_root_.SheafOfModules.{u} X.ringCatSheaf),
      S.ShortExact ∧ T.ShortExact ∧
      SheafOfModules.IsCoherent S.X₁ ∧ SheafOfModules.IsCoherent S.X₂ ∧
        SheafOfModules.IsCoherent S.X₃ ∧
      SheafOfModules.IsCoherent T.X₁ ∧ SheafOfModules.IsCoherent T.X₂ ∧
        SheafOfModules.IsCoherent T.X₃ ∧
      Nonempty (S.X₂ ≅ G) ∧
      Nonempty (T.X₂ ≅ tensorProduct X.sheaf.obj X.ringCatSheaf.property G L) ∧
      Nonempty (S.X₁ ≅ T.X₁) ∧
      IsNowhereDense (SheafOfModules.supp S.X₃) ∧
      IsNowhereDense (SheafOfModules.supp T.X₃) ∧
      natDimSupp S.X₃ < natDimSupp G ∧ natDimSupp T.X₃ < natDimSupp G := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hsupp' : (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules G).supp = Set.univ := hsupp
  have : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := hLinv
  have hGLcoh : (tensorModulesDecl X G L).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X G L
  have : SheafOfModules.IsCoherent G := hG
  have hPcoh := isCoherent_denominatorIdealTimesModule hLinv hG s
  have := denominatorIdealTimesModuleι_mono X L G s
  have := denominatorIdealTimesModuleMul_mono X L G s hLinv hs hemb hsupp'
  have hCιcoh := _root_.DCAG.SheafOfModules.isCoherent_cokernel
    (M := denominatorIdealTimesModule X L G s) (N := G) (denominatorIdealTimesModuleι X L G s)
  have hCμcoh :=
    _root_.DCAG.SheafOfModules.isCoherent_cokernel (M := denominatorIdealTimesModule X L G s)
    (N := tensorModulesDecl X G L)
    (denominatorIdealTimesModuleMul X L G s hLinv hs hemb hsupp').val
  have hbad := denominatorBadLocus_isNowhereDense X L s hLinv hs
  have hndι := hbad.mono (denominatorIdealTimesModuleι_cokernel_support X L G s)
  have hndμ := hbad.mono
    (denominatorIdealTimesModuleMul_cokernel_supp X L G s hLinv hs hemb hsupp')
  exact ⟨ShortComplex.mk (denominatorIdealTimesModuleι X L G s)
      (cokernel.π (denominatorIdealTimesModuleι X L G s)) (cokernel.condition _),
    ShortComplex.mk (denominatorIdealTimesModuleMul X L G s hLinv hs hemb hsupp').val
      (cokernel.π (denominatorIdealTimesModuleMul X L G s hLinv hs hemb hsupp').val)
      (cokernel.condition _),
    ShortComplex.shortExact_mk_cokernel_π _, ShortComplex.shortExact_mk_cokernel_π _,
    hPcoh, hG, hCιcoh, hPcoh, hGLcoh, hCμcoh,
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, hndι, hndμ,
    natDimSupp_lt_natDimSupp_of_isNowhereDense_of_supp_eq_univ k f G _ hCιcoh hsupp hndι hG0,
    natDimSupp_lt_natDimSupp_of_isNowhereDense_of_supp_eq_univ k f G _ hCμcoh hsupp hndμ hG0⟩

/-- The statement of `exists_differenceSequences_core` for the tensor product
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf`. -/
theorem exists_differenceSequences_of_supp_eq_univ (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (G : X.Modules) (hG : SheafOfModules.IsCoherent G) (hG0 : natDimSupp G ≠ 0)
    (hemb : HasNoEmbeddedAssociatedPoints G)
    (hsupp : SheafOfModules.supp G = Set.univ)
    (s : MeromorphicSection X.sheaf L) (hs : IsRegularMeromorphicSection X.sheaf L s) :
    ∃ S T : ShortComplex X.Modules,
      S.ShortExact ∧ T.ShortExact ∧
      SheafOfModules.IsCoherent S.X₁ ∧ SheafOfModules.IsCoherent S.X₂ ∧
        SheafOfModules.IsCoherent S.X₃ ∧
      SheafOfModules.IsCoherent T.X₁ ∧ SheafOfModules.IsCoherent T.X₂ ∧
        SheafOfModules.IsCoherent T.X₃ ∧
      Nonempty (S.X₂ ≅ G) ∧
      Nonempty (T.X₂ ≅ ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          (X.ringCatSheaf.2)⟩).obj (G)).obj (L)) : X.Modules)) ∧
      Nonempty (S.X₁ ≅ T.X₁) ∧
      IsNowhereDense (SheafOfModules.supp S.X₃) ∧
      IsNowhereDense (SheafOfModules.supp T.X₃) ∧
      natDimSupp S.X₃ < natDimSupp G ∧ natDimSupp T.X₃ < natDimSupp G :=
  exists_differenceSequences_core k f L
    (inferInstanceAs (DCAG.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.2 L)) G hG hG0 hemb hsupp s hs

end AlgebraicGeometry

end
