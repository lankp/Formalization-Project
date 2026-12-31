/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ProductModuleLimit.lean and
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ProductModuleObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; merged and revised, with a new
proof.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationModuleColimitTheorem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ProductLimitSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Quot.CoherentStackLimitSystem
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitContainment
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward

/-!
# Modules on the products of an algebraic space with a system of affine schemes

Let `X₀` be an algebraic space over `S` and `T` a cofiltered system of affine schemes over `S` with
limit `c`.  Then `X₀ ×_S c.pt` is the limit of the `X₀ ×_S T j`, and a finitely presented module on
it comes from some `X₀ ×_S T j`.

## Main definitions

* `AlgebraicGeometry.Space.productSpaceSystem`: the system of the algebraic spaces `X₀ ×_S T j`.
* `AlgebraicGeometry.Space.productSpaceCone`: the space `X₀ ×_S c.pt` over the system.

## Main results

* `AlgebraicGeometry.Space.isLimitProductSpaceCone`
* `AlgebraicGeometry.Space.exists_modulePullback_productSpaceConeMap_iso`

## References

* [Stacks Project, Tag 07V7](https://stacks.math.columbia.edu/tag/07V7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X₀ : AlgebraicSpaces B S hS)
  {I : Type u} [Category.{u} I] (T : I ⥤ BigFppfOver B S hS) (c : Cone T)

/-- The projection `X₀ ×_S c.pt ⟶ X₀ ×_S T k` for a cone `c`. -/
noncomputable abbrev productSpaceConeMap (k : I) :
    productSpace X₀ c.pt ⟶ productSpace X₀ (T.obj k) :=
  productSpaceMap X₀ (V := c.pt) (c.π.app k)

/-- The inverse system of the algebraic spaces `X₀ ×_S T j`. -/
noncomputable def productSpaceSystem : I ⥤ AlgebraicSpaces B S hS where
  obj j := productSpace X₀ (T.obj j)
  map e := productSpaceMap X₀ (T.map e)
  map_id j := ObjectProperty.hom_ext _ (by simp [productSpaceMap_hom, productSpace])
  map_comp e e' := by rw [T.map_comp, productSpaceMap_comp]

/-- The algebraic space `X₀ ×_S c.pt` as a cone over the system of the `X₀ ×_S T j`. -/
noncomputable def productSpaceCone : Cone (productSpaceSystem X₀ T) where
  pt := productSpace X₀ c.pt
  π :=
    { app := productSpaceConeMap X₀ T c
      naturality _ _ e := (Category.id_comp _).trans <|
        (congrArg (productSpaceMap X₀) (c.w e)).symm.trans (productSpaceMap_comp X₀ _ _) }

/-- The projections of the system of the `X₀ ×_S T j` to the system `T`. -/
noncomputable def productSpaceSystemFst :
    productSpaceSystem X₀ T ⋙ ObjectProperty.ι _ ⟶ T ⋙ yoneda where
  app j := (productSpaceFst X₀ (T.obj j)).hom
  naturality _ _ e := (isPullback_productSpaceMap X₀ (T.map e)).w

/-- The squares of the projections of the `X₀ ×_S T j` to the `T j` are cartesian. -/
theorem equifibered_productSpaceSystemFst :
    NatTrans.Equifibered (productSpaceSystemFst X₀ T) :=
  fun _ _ e ↦ isPullback_productSpaceMap X₀ (T.map e)

variable {T c} [IsCofiltered I]

/-- The algebraic space `X₀ ×_S c.pt` is the limit of the `X₀ ×_S T j` if `c.pt` is the limit of the
`T j` in schemes. -/
noncomputable def isLimitProductSpaceCone
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) :
    IsLimit ((ObjectProperty.ι _).mapCone (productSpaceCone X₀ T c)) :=
  have : IsConnected I := IsCofiltered.isConnected I
  isLimitOfIsPullbackAtStage (equifibered_productSpaceSystemFst X₀ T)
    (isLimitOfPreserves yoneda (isLimitOfReflects (BigFppfOver.toScheme B S hS) hc)) _
    (productSpaceFst X₀ c.pt).hom (fun j ↦ (isPullback_productSpaceMap X₀ (c.π.app j)).w)
    (IsCofiltered.nonempty (C := I)).some (isPullback_productSpaceMap X₀ (c.π.app _))

variable [∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj (T.obj i))]

omit [IsCofiltered I] in
variable (T) in
/-- The transition morphisms of the system of the `X₀ ×_S T j` are affine if the `T j` are. -/
theorem isAffineHom_productSpaceSystem_map {i j : I} (e : i ⟶ j) :
    IsAffineHom B S hS ((productSpaceSystem X₀ T).map e).hom :=
  isAffineHom_of_isPullback (isPullback_productSpaceMap X₀ (T.map e)).flip
    (isAffineHom_yoneda_map B S hS (T.map e))

/-- Let `c` be a limit in schemes of the affine schemes `T j`, and let `X₀ ×_S T i₀` be
quasi-compact and quasi-separated.  A finitely presented module on `X₀ ×_S c.pt` is the inverse
image of a finitely presented module on some `X₀ ×_S T j` with `j ⟶ i₀`. -/
theorem exists_modulePullback_productSpaceConeMap_iso (X₀ : AlgebraicSpaces B S hS)
    (c : Cone T) (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) (i₀ : I)
    (hqc : IsQuasiCompactSpace B S hS (productSpace X₀ (T.obj i₀)).1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS (productSpace X₀ (T.obj i₀)).1)
    (G : Modules.{u, u} B S hS (productSpace X₀ c.pt).1 (productSpace X₀ c.pt).2)
    (hG : G.IsFinitePresentationOnSite) :
    ∃ (j : I) (_ : j ⟶ i₀) (N : Modules.{u, u} B S hS (productSpace X₀ (T.obj j)).1
        (productSpace X₀ (T.obj j)).2),
      N.IsFinitePresentationOnSite ∧
        Nonempty ((modulePullback B S hS (productSpaceConeMap X₀ T c j)).obj N ≅ G) := by
  let T' : Over i₀ ⥤ BigFppfOver B S hS := Over.forget i₀ ⋙ T
  have : ∀ k, IsAffine ((BigFppfOver.toScheme B S hS).obj (T'.obj k)) := fun k ↦
    inferInstanceAs (IsAffine ((BigFppfOver.toScheme B S hS).obj (T.obj k.left)))
  have hc' : IsLimit ((BigFppfOver.toScheme B S hS).mapCone (c.whisker (Over.forget i₀))) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) _).symm hc
  have hA (k : Over i₀) : IsAffineHom B S hS (productSpaceMap X₀ (T.map k.hom)).hom :=
    isAffineHom_productSpaceSystem_map X₀ T k.hom
  have hspace (V : BigFppfOver B S hS) := (productSpace X₀ V).2
  obtain ⟨k, N, hN, ⟨e⟩⟩ := exists_iso_modulePullback (D := productSpaceSystem X₀ T')
    (c := productSpaceCone X₀ T' (c.whisker (Over.forget i₀)))
    (isAffineHom_productSpaceSystem_map X₀ T') (isLimitProductSpaceCone X₀ hc')
    ((SiteContainsBaseChangeLimits.of_isLimit_toScheme T' hc').of_equifibered
      (equifibered_productSpaceSystemFst X₀ T'))
    (fun k ↦ isQuasiCompactSpace_source_of_isQuasiCompact B S hS (hspace _) hqc
      (isQuasiCompact_of_isAffineHom B S hS _ (hspace _) (hspace _) (hA k)))
    (fun k ↦ isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS (hspace _) hqs
      (isQuasiSeparated_of_isSeparated B S hS
        (isSeparated_of_isAffineHom B S hS _ (hspace _) (hspace _) (hA k)))) G hG
  exact ⟨k.left, k.hom, N, hN, ⟨e.symm⟩⟩

end AlgebraicGeometry.Space
