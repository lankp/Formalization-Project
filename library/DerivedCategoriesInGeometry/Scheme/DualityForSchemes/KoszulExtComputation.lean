/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulExtComputation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulHomComplexVanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulStrictPerfection
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomKFlat
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.DerivedCategories.HomologyOfZeroDifferentials

/-!
# The Ext sheaves of the quotient by a Koszul-regular ideal

Let `O♯` be a sheaf of commutative rings on a space and `φ : (O♯)ʳ ⟶ O♯` a morphism of sheaves of
modules whose Koszul complex `K` resolves the quotient `O♯/I`. Then `Ext^n_{O♯}(O♯/I, O♯/I) ≅
SheafHom_{O♯}(⋀ⁿ((O♯)ʳ), O♯/I)`: the Hom complex out of `K` into the quotient has zero differential,
and each of its terms has one nonzero component.

## Main definitions

* `AlgebraicGeometry.RingedSite.homDegreeIsoSingle`: the degree-`n` term of the internal Hom complex
  into a complex concentrated in degree zero is `SheafHom(E^{-n}, N)`.
* `DCAG.RegularSequence.KoszulChainData.extIsoInternalHom`: the Ext sheaves of `O♯/I` are the
  internal Hom sheaves out of the terms of the Koszul complex.
* `DCAG.RegularSequence.KoszulChainData.extIsoInternalHomExteriorPower`: the same with exterior
  powers.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex

universe v u

namespace DCAG.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The projection of a product to a factor is an isomorphism if every other factor is a zero
object. -/
theorem isIso_fan_proj_of_isZero {β : Type*} {f : β → C} {c : Fan f}
    (hc : IsLimit c) (b : β) (hz : ∀ b' : β, b' ≠ b → IsZero (f b')) :
    IsIso (c.proj b) := by
  classical
  refine ⟨Fan.IsLimit.lift hc
    (Function.update (fun b' : β ↦ (0 : f b ⟶ f b')) b (𝟙 (f b))), ?_, ?_⟩
  · refine Fan.IsLimit.hom_ext hc _ _ fun b' ↦ ?_
    rcases eq_or_ne b' b with rfl | hb'
    · rw [Category.assoc, Fan.IsLimit.fac hc, Function.update_self, Category.comp_id,
        Category.id_comp]
    · exact (hz b' hb').eq_of_tgt _ _
  · rw [Fan.IsLimit.fac hc, Function.update_self]

end DCAG.Limits

namespace AlgebraicGeometry.RingedSite

variable (Y : RingedSite.{u, u, u}) [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The degree-`n` term of the internal Hom complex into a complex concentrated in degree zero
projects isomorphically to its component out of degree `-n`. -/
theorem isIso_homDegreeProjection_single
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (N : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (n : ℤ) :
    IsIso (homDegreeProjection Y E
      ((single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (ComplexShape.up ℤ) 0).obj N) n n) := by
  have hz : ∀ q : ℤ, q ≠ n → IsZero (internalHomSheaf Y (E.X (-q))
      (((single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (ComplexShape.up ℤ) 0).obj N).X (n - q))) := by
    intro q hq
    exact DCAG.SheafOfModules.internalHomSheaf_isZero_of_isZero_target Y
      (isZero_single_obj_X (ComplexShape.up ℤ) 0 N (n - q) (by lia))
  exact DCAG.Limits.isIso_fan_proj_of_isZero (homDegreeIsLimit Y E _ n) n hz

/-- The degree-`n` term of the internal Hom complex into a complex concentrated in degree zero is
`SheafHom(E^{-n}, N)`. -/
noncomputable def homDegreeIsoSingle
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (N : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (n : ℤ) :
    (sheafHomComplex Y E
        ((single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          (ComplexShape.up ℤ) 0).obj N)).obj.X n ≅
      internalHomSheaf Y (E.X (-n)) N :=
  have := isIso_homDegreeProjection_single Y E N n
  asIso (homDegreeProjection Y E _ n n) ≪≫
    eqToIso (congrArg (internalHomSheaf Y (E.X (-n))) (by rw [sub_self]; rfl))

end AlgebraicGeometry.RingedSite

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.SheafOfModules DCAG.ChainComplex

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Rc)}

/-- If the Koszul complex of `φ` resolves the quotient, then `Ext^n_{O♯}(O♯/I, O♯/I) ≅
SheafHom_{O♯}(K_n, O♯/I)` for every `n`, where `K_n` is the degree-`n` term of the Koszul complex.
-/
noncomputable def extIsoInternalHom (K : KoszulChainData.{u, u, u} A φ)
    [QuasiIso K.augmentation] (n : ℤ) :
    derivedSheafExt Rc
        (DerivedCategory.Q.obj
          ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ))))
        (DerivedCategory.Q.obj
          ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ)))) n ≅
      RingedSite.internalHomSheaf (ringedSite Rc) (K.chain.X n) (quotient Rc (φ := φ)) :=
  derivedSheafExtIsoHomologyCochain Rc K _ n ≪≫
    DCAG.CochainComplex.intHomologyIsoX _ (sheafHomComplex_d_eq_zero K) n ≪≫
    RingedSite.homDegreeIsoSingle (ringedSite Rc) (cochain Rc K) (quotient Rc (φ := φ)) n ≪≫
    eqToIso (congrArg (fun M ↦ RingedSite.internalHomSheaf (ringedSite Rc) M
      (quotient Rc (φ := φ))) (congrArg K.chain.X (neg_neg n)))

/-- If the Koszul complex of `φ` resolves the quotient, then `Ext^m_{O♯}(O♯/I, O♯/I) ≅
SheafHom_{O♯}(⋀ᵐ((O♯)ʳ), O♯/I)` for every natural number `m`. -/
noncomputable def extIsoInternalHomExteriorPower (K : KoszulChainData.{u, u, u} A φ)
    [QuasiIso K.augmentation] (m : ℕ) :
    derivedSheafExt Rc
        (DerivedCategory.Q.obj
          ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ))))
        (DerivedCategory.Q.obj
          ((single (StructureSheafModules Rc) (ComplexShape.up ℤ) 0).obj
            (quotient Rc (φ := φ)))) ((m : ℕ) : ℤ) ≅
      RingedSite.internalHomSheaf (ringedSite Rc) (A.exteriorPower m) (quotient Rc (φ := φ)) :=
  extIsoInternalHom Rc K ((m : ℕ) : ℤ) ≪≫
    eqToIso (congrArg (fun M ↦ RingedSite.internalHomSheaf (ringedSite Rc) M
      (quotient Rc (φ := φ))) (K.chain_X ((m : ℕ) : ℤ)))

end DCAG.RegularSequence.KoszulChainData
