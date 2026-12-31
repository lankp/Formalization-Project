/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/FibrePowerSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdUnderlying
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.ProductOverBase
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.Variety.EulerChar.BaseChange
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated

/-!
# Finite fibre products in the big fppf site

## Main definitions

* `DCAG.Chow.overProdLift`: the morphism to a finite fibre product given by its components.
* `AlgebraicGeometry.Space.overProdObj`: the fibre product over `S` of finitely many schemes of the
  site, as an object of the site, with its projections `overProdObjπ` and morphisms
  `overProdObjLift` to it.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Chow

variable {S : Scheme.{u}}

/-- The empty fibre product over `S` is `S`. -/
def overProdFinZeroIso {Y : Fin 0 → Scheme.{u}} (g : ∀ i, Y i ⟶ S) :
    (overProd g).left ≅ S := by
  refine (Over.forget S).mapIso ((limit.isLimit _).conePointUniqueUpToIso
    (?_ : IsLimit (Fan.mk (f := fun i ↦ Over.mk (g i)) (Over.mk (𝟙 S)) fun i ↦ Fin.elim0 i)))
  exact
    { lift := fun t ↦ Over.homMk t.pt.hom
      fac := fun _ i ↦ Fin.elim0 i.as
      uniq := fun _ m _ ↦ by
        ext
        exact (Category.comp_id m.left).symm.trans m.w }

/-- The fibre product of `n + 1` schemes over `S` is that of the first and of the fibre product of
the others. -/
def overProdFinSuccIso {n : ℕ} {Y : Fin (n + 1) → Scheme.{u}} (g : ∀ i, Y i ⟶ S) :
    (overProd g).left ≅ pullback (g 0) (overProd fun i : Fin n ↦ g i.succ).hom :=
  (Over.forget S).mapIso
      ((limit.isLimit _).conePointUniqueUpToIso
        (extendFanIsLimit (fun i ↦ Over.mk (g i)) (limit.isLimit _)
          (prodIsProd (Over.mk (g 0)) (overProd fun i : Fin n ↦ g i.succ)))) ≪≫
    Over.prodLeftIsoPullback (Over.mk (g 0)) (overProd fun i : Fin n ↦ g i.succ)

/-- The morphism over `S` to a finite fibre product with components `f i`. -/
def overProdLift {T : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S)
    (t : T ⟶ S) (f : ∀ i, T ⟶ Y i) (hf : ∀ i, f i ≫ g i = t) : T ⟶ (overProd g).left :=
  (Pi.lift fun i ↦ (Over.homMk (f i) (hf i) : Over.mk t ⟶ Over.mk (g i))).left

/-- The components of `overProdLift` are the given morphisms. -/
@[simp]
theorem overProdLift_comp_π {T : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}}
    (g : ∀ i, Y i ⟶ S) (t : T ⟶ S) (f : ∀ i, T ⟶ Y i) (hf : ∀ i, f i ≫ g i = t) (i : Fin n) :
    overProdLift g t f hf ≫ overProdπ g i = f i :=
  congrArg Over.Hom.left (Pi.lift_comp_π _ i)

/-- The morphism `overProdLift` is a morphism over `S`. -/
@[simp]
theorem overProdLift_comp_hom {T : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}}
    (g : ∀ i, Y i ⟶ S) (t : T ⟶ S) (f : ∀ i, T ⟶ Y i) (hf : ∀ i, f i ≫ g i = t) :
    overProdLift g t f hf ≫ (overProd g).hom = t :=
  (Pi.lift fun i ↦ (Over.homMk (f i) (hf i) : Over.mk t ⟶ Over.mk (g i))).w

end DCAG.Chow

namespace AlgebraicGeometry

/-- The size of a finite fibre product over `S` is less than `κ` if those of `S` and of the factors
are. -/
theorem Scheme.size_overProd_lt {κ : Cardinal.{u}} {S : Scheme.{u}} (hS : S.size < κ) :
    ∀ (n : ℕ) {Y : Fin n → Scheme.{u}} (g : ∀ i, Y i ⟶ S), (∀ i, (Y i).size < κ) →
      (DCAG.Chow.overProd g).left.size < κ
  | 0, _, g, _ => by
      rw [Scheme.size_congr (DCAG.Chow.overProdFinZeroIso g)]; exact hS
  | n + 1, _, g, hY => by
      rw [Scheme.size_congr (DCAG.Chow.overProdFinSuccIso g)]
      exact Scheme.size_pullback_lt _ _ (hY 0)
        (Scheme.size_overProd_lt hS n _ fun i ↦ hY i.succ)

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The fibre product over `S` of finitely many schemes of the site, as an object of the site. -/
def overProdObj {n : ℕ} (Y : Fin n → BigFppfOver B S hS) : BigFppfOver B S hS :=
  siteObject B S hS
    (Scheme.size_overProd_lt hS n (fun i ↦ B.inclusion.map (Y i).hom) fun i ↦ (Y i).left.2)
    (DCAG.Chow.overProd fun i ↦ B.inclusion.map (Y i).hom).hom

/-- The structure morphism of `overProdObj` is that of the fibre product. -/
theorem overProdObj_hom {n : ℕ} (Y : Fin n → BigFppfOver B S hS) :
    B.inclusion.map (overProdObj B S hS Y).hom =
      (DCAG.Chow.overProd fun i ↦ B.inclusion.map (Y i).hom).hom :=
  rfl

/-- The projection of `overProdObj` to a factor. -/
def overProdObjπ {n : ℕ} (Y : Fin n → BigFppfOver B S hS) (i : Fin n) :
    overProdObj B S hS Y ⟶ Y i :=
  Over.homMk
    (ObjectProperty.homMk (DCAG.Chow.overProdπ (fun i ↦ B.inclusion.map (Y i).hom) i))
    (ObjectProperty.hom_ext _ (DCAG.Chow.overProdπ_comp (fun i ↦ B.inclusion.map (Y i).hom) i))

/-- The morphism of schemes underlying `overProdObjπ` is the projection of the fibre product. -/
theorem overProdObjπ_toScheme {n : ℕ} (Y : Fin n → BigFppfOver B S hS) (i : Fin n) :
    (BigFppfOver.toScheme B S hS).map (overProdObjπ B S hS Y i) =
      DCAG.Chow.overProdπ (fun i ↦ B.inclusion.map (Y i).hom) i :=
  rfl

/-- The morphism to `overProdObj` with components `f i`. -/
def overProdObjLift {n : ℕ} (Y : Fin n → BigFppfOver B S hS) (T : BigFppfOver B S hS)
    (f : ∀ i, T ⟶ Y i) : T ⟶ overProdObj B S hS Y :=
  BigFppfOver.homMk B S hS _ _
    (DCAG.Chow.overProdLift (fun i ↦ B.inclusion.map (Y i).hom)
      (B.inclusion.map T.hom) (fun i ↦ (BigFppfOver.toScheme B S hS).map (f i))
      fun i ↦ by
        rw [show (BigFppfOver.toScheme B S hS).map (f i) = B.inclusion.map (f i).left from rfl,
          ← Functor.map_comp, Over.w])
    (DCAG.Chow.overProdLift_comp_hom _ _ _ _)

/-- The components of `overProdObjLift` are the given morphisms. -/
theorem overProdObjLift_comp_π {n : ℕ} (Y : Fin n → BigFppfOver B S hS)
    (T : BigFppfOver B S hS) (f : ∀ i, T ⟶ Y i) (i : Fin n) :
    overProdObjLift B S hS Y T f ≫ overProdObjπ B S hS Y i = f i :=
  BigFppfOver.map_toScheme_injective B S hS
    (DCAG.Chow.overProdLift_comp_π (fun i ↦ B.inclusion.map (Y i).hom)
      (B.inclusion.map T.hom) (fun i ↦ (BigFppfOver.toScheme B S hS).map (f i)) _ i)

end Space

end AlgebraicGeometry

end
