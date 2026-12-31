/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleEquiUniverseModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimitsSections
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport

/-!
# A small model of the small étale ringed site

The small étale site of an algebraic space $F$ over $S$ is essentially small in the universe of its
schemes. It is equivalent to a ringed site with objects in that universe, with the same categories
of modules.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtaleModel`: the small category.
* `AlgebraicGeometry.Space.smallEtaleModelRingedSite`: the ringed site on it.
* `AlgebraicGeometry.Space.modulesEquivModelModules`: the equivalence of the $𝒪_F$-modules with the
  modules on the model.

## Main results

* `AlgebraicGeometry.Space.preservesColimitsOfShape_coyoneda_of_model`: $Hom(G, -)$ preserves
  colimits if it does on the model.
* `AlgebraicGeometry.Space.preservesColimitsOfShape_coyoneda_of_isFinitePresentation_model`: $Hom(G,
  -)$ preserves filtered colimits for $G$ of finite presentation on the model, under a condition on
  the site.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 0GMR](https://stacks.math.columbia.edu/tag/0GMR)
* [Stacks Project, Tag 0GMZ](https://stacks.math.columbia.edu/tag/0GMZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules.SiteTransport

/-! ### Localized sites -/

section FinitePresentation

universe w u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

/-- An equivalence of sites induces an equivalence of the localized sites at an object. -/
instance overPostTransport_isDenseSubsite (e : C' ≌ C) [e.inverse.IsDenseSubsite J J']
    (V : C') :
    (Over.post (X := V) e.functor).IsDenseSubsite (J'.over V) (J.over (e.functor.obj V)) where
  functorPushforward_mem_iff := by
    intro X T
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post]
    exact e.functor.functorPushforward_mem_iff J' J

end FinitePresentation

/-! ### Morphisms out of an object -/

section Coyoneda

universe a b x y k

variable {A : Type x} [Category.{max a b} A] {D : Type y} [Category.{b} D]

/-- For an equivalence $E$, the functor $Hom(G, -)$ is $E$ followed by $Hom(E(G), -)$. -/
noncomputable def coyonedaUliftIsoOfEquivalence (E : A ≌ D) (G : A) :
    coyoneda.obj (Opposite.op G) ≅
      E.functor ⋙ coyoneda.obj (Opposite.op (E.functor.obj G)) ⋙ uliftFunctor.{a, b} :=
  NatIso.ofComponents
    (fun X ↦ Equiv.toIso
      { toFun := fun f ↦ ULift.up (E.functor.map f)
        invFun := fun f ↦ E.functor.preimage f.down
        left_inv := fun f ↦ E.functor.preimage_map f
        right_inv := fun f ↦ ULift.ext (E.functor.map_preimage f.down) })
    (fun {X Y} g ↦ by
      ext f
      exact ULift.ext (E.functor.map_comp f g))

/-- Let `E` be an equivalence of categories. The functor $Hom(G, -)$ preserves colimits of a given
shape if $Hom(E(G), -)$ does. -/
theorem preservesColimitsOfShape_coyoneda_of_equivalence (E : A ≌ D) (G : A) (K : Type k)
    [Category.{k} K]
    [PreservesColimitsOfShape K (coyoneda.obj (Opposite.op (E.functor.obj G)))] :
    PreservesColimitsOfShape K (coyoneda.obj (Opposite.op G)) := by
  have _ : PreservesColimitsOfShape K E.functor :=
    (E.toAdjunction.leftAdjoint_preservesColimits).preservesColimitsOfShape
  have _ : PreservesColimitsOfShape K
      (E.functor ⋙ coyoneda.obj (Opposite.op (E.functor.obj G)) ⋙ uliftFunctor.{a, b}) :=
    inferInstance
  exact preservesColimitsOfShape_of_natIso (coyonedaUliftIsoOfEquivalence E G).symm

end Coyoneda

end DCAG.SheafOfModules.SiteTransport

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A category equivalent to the small étale site of $F$ with objects in the universe of the
schemes. -/
abbrev SmallEtaleModel : Type u := SmallModel.{u} (SmallEtale B S hS F)

/-- The equivalence of the model with the small étale site of $F$. -/
noncomputable def smallEtaleModelEquivalence :
    SmallEtaleModel B S hS F ≌ SmallEtale B S hS F where
  functor := (equivSmallModel.{u} (SmallEtale B S hS F)).inverse
  inverse := (equivSmallModel.{u} (SmallEtale B S hS F)).functor
  unitIso := (equivSmallModel.{u} (SmallEtale B S hS F)).counitIso.symm
  counitIso := (equivSmallModel.{u} (SmallEtale B S hS F)).unitIso.symm
  functor_unitIso_comp _ := by simp

/-- The topology on the model given by the small étale topology of $F$. -/
noncomputable abbrev smallEtaleModelTopology : GrothendieckTopology (SmallEtaleModel B S hS F) :=
  RingedTopos.smallModelTopology (SmallEtale.topology B S hS F)

/-- The equivalence from the model to the small étale site is continuous. -/
instance smallEtaleModelEquivalence_functor_isContinuous :
    (smallEtaleModelEquivalence B S hS F).functor.IsContinuous
      (smallEtaleModelTopology B S hS F) (SmallEtale.topology B S hS F) :=
  inferInstanceAs ((equivSmallModel.{u} (SmallEtale B S hS F)).inverse.IsContinuous _ _)

/-- The equivalence from the small étale site to the model is continuous. -/
instance smallEtaleModelEquivalence_inverse_isContinuous :
    (smallEtaleModelEquivalence B S hS F).inverse.IsContinuous
      (SmallEtale.topology B S hS F) (smallEtaleModelTopology B S hS F) :=
  inferInstanceAs ((equivSmallModel.{u} (SmallEtale B S hS F)).functor.IsContinuous _ _)

/-- The equivalence from the model to the small étale ringed site is continuous. -/
instance smallEtaleRingedSite_functor_isContinuous (hF : IsAlgebraicSpace B S hS F) :
    (smallEtaleModelEquivalence B S hS F).functor.IsContinuous
      (smallEtaleModelTopology B S hS F) (smallEtaleRingedSite B S hS F hF).J := by
  change (smallEtaleModelEquivalence B S hS F).functor.IsContinuous
    (smallEtaleModelTopology B S hS F) (SmallEtale.topology B S hS F)
  infer_instance

/-- The equivalence from the small étale ringed site to the model is continuous. -/
instance smallEtaleRingedSite_inverse_isContinuous (hF : IsAlgebraicSpace B S hS F) :
    (smallEtaleModelEquivalence B S hS F).inverse.IsContinuous
      (smallEtaleRingedSite B S hS F hF).J (smallEtaleModelTopology B S hS F) := by
  change (smallEtaleModelEquivalence B S hS F).inverse.IsContinuous
    (SmallEtale.topology B S hS F) (smallEtaleModelTopology B S hS F)
  infer_instance

/-- The small étale site of $F$ is a dense subsite of the model. -/
instance smallEtaleModelEquivalence_inverse_isDenseSubsite :
    (smallEtaleModelEquivalence B S hS F).inverse.IsDenseSubsite
      (SmallEtale.topology B S hS F) (smallEtaleModelTopology B S hS F) :=
  inferInstanceAs ((equivSmallModel.{u} (SmallEtale B S hS F)).functor.IsDenseSubsite _ _)

/-- The model of the small étale site of the algebraic space $F$ as a ringed site, with the
structure sheaf of $F$. -/
noncomputable def smallEtaleModelRingedSite (hF : IsAlgebraicSpace B S hS F) :
    RingedSite.{u, u, u} where
  C := SmallEtaleModel B S hS F
  J := smallEtaleModelTopology B S hS F
  O := RingedTopos.smallModelStructureSheaf (SmallEtale.topology B S hS F)
    (structureSheaf B S hS F hF)

/-- The equivalence from the model as a ringed site to the small étale ringed site is continuous. -/
instance smallEtaleModelRingedSite_functor_isContinuous (hF : IsAlgebraicSpace B S hS F) :
    (smallEtaleModelEquivalence B S hS F).functor.IsContinuous
      (smallEtaleModelRingedSite B S hS F hF).J (smallEtaleRingedSite B S hS F hF).J := by
  change (smallEtaleModelEquivalence B S hS F).functor.IsContinuous
    (smallEtaleModelTopology B S hS F) (SmallEtale.topology B S hS F)
  infer_instance

/-- The equivalence from the small étale ringed site to the model as a ringed site is continuous. -/
instance smallEtaleModelRingedSite_inverse_isContinuous (hF : IsAlgebraicSpace B S hS F) :
    (smallEtaleModelEquivalence B S hS F).inverse.IsContinuous
      (smallEtaleRingedSite B S hS F hF).J (smallEtaleModelRingedSite B S hS F hF).J := by
  change (smallEtaleModelEquivalence B S hS F).inverse.IsContinuous
    (SmallEtale.topology B S hS F) (smallEtaleModelTopology B S hS F)
  infer_instance

/-- The $𝒪_F$-modules are equivalent to the sheaves of modules on the model of the small étale
ringed site. -/
noncomputable def modulesEquivModelModules (hF : IsAlgebraicSpace B S hS F) :
    Modules.{u, u} B S hS F hF ≌
      SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O) :=
  DCAG.SheafOfModules.reindexEquivalence (smallEtaleModelEquivalence B S hS F)
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)

/-- The functor $Hom(G, -)$ on $𝒪_F$-modules preserves colimits of a given shape if it does for the
module of $G$ on the model. -/
theorem preservesColimitsOfShape_coyoneda_of_model (hF : IsAlgebraicSpace B S hS F)
    (G : Modules.{u, u} B S hS F hF) (K : Type u) [Category.{u} K]
    [PreservesColimitsOfShape K
      (coyoneda.obj (Opposite.op ((modulesEquivModelModules B S hS F hF).functor.obj G)))] :
    PreservesColimitsOfShape K (coyoneda.obj (Opposite.op G)) :=
  DCAG.SheafOfModules.SiteTransport.preservesColimitsOfShape_coyoneda_of_equivalence.{u + 1, u,
    u + 1, u + 1, u} (modulesEquivModelModules B S hS F hF) G K

/-- Let the module of $G$ on the model be of finite presentation. Assume that every sheaf of sets
covering the final one receives a morphism from a sheaf $L$ of a set $T$ that covers the final one,
and that $L × L$ is quasi-compact for $L$ in $T$. Then $Hom(G, -)$ preserves filtered colimits of
$𝒪_F$-modules. -/
theorem preservesColimitsOfShape_coyoneda_of_isFinitePresentation_model
    (hF : IsAlgebraicSpace B S hS F) (G : Modules.{u, u} B S hS F hF)
    (hG : ((modulesEquivModelModules B S hS F hF).functor.obj G).IsFinitePresentation)
    (K : Type u) [Category.{u} K] [IsFiltered K]
    (hX : ∃ T : Set (Sheaf (smallEtaleModelRingedSite B S hS F hF).J (Type u)),
      (∀ H : Sheaf (smallEtaleModelRingedSite B S hS F hF).J (Type u),
          Sheaf.IsLocallySurjective (terminal.from H) →
            ∃ L ∈ T, Nonempty (L ⟶ H) ∧ Sheaf.IsLocallySurjective (terminal.from L)) ∧
        ∀ L ∈ T, Sheaf.IsQuasiCompact (L ⨯ L)) :
    PreservesColimitsOfShape K (coyoneda.obj (Opposite.op G)) :=
  have _ := hG
  have _ : PreservesColimitsOfShape K (coyoneda.obj
      (Opposite.op ((modulesEquivModelModules B S hS F hF).functor.obj G))) :=
    DCAG.SheafOfModules.InternalHom.coyoneda_preservesColimitsOfShape_of_isFinitePresentation
      (smallEtaleModelRingedSite B S hS F hF) _ K hX
  preservesColimitsOfShape_coyoneda_of_model B S hS F hF G K

end AlgebraicGeometry.Space

end
