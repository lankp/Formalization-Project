/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FiniteAlgebraSurjectiveSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafIdealQuotient
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafIdealQuotientCokernel
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafIdealQuotientLift
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SurjectiveFinitePresentationSystem
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import Preliminaries.ModulesOnSites.IdealSubsheafLocal

/-!
# A finite quasi-coherent algebra as a directed colimit with surjective transition maps

Let `Y` be an algebraic space over `S`, `ℬ` a quasi-coherent `𝒪_Y`-algebra of finite presentation
and `ℐ_p` a filtered family of quasi-coherent sheaves of ideals of `ℬ` of finite type. The quotients
`ℬ/ℐ_p` form a system of quasi-coherent algebras of finite presentation with surjective transition
maps. If one of them is finite, then so are all later ones.

## Main definitions

* `AlgebraicGeometry.Space.idealQuotientDiagram`: the diagram `p ↦ ℬ/ℐ_p` of quotients of an algebra
  sheaf by a growing family of sheaves of ideals.

## Main results

* `DCAG.FiniteAlgebraSurjectiveSystem.exists_directed_of_filtered_colimit_hom`: a filtered colimit
  with an essentially `t`-small index is a directed colimit over a preorder in `Type t`, whose
  objects and transition maps keep given properties of the objects and maps of the diagram.
* `AlgebraicGeometry.Space.AlgebraSheaf.IsIntegral.of_surjective_app`: the target of a morphism of
  algebra sheaves which is surjective on the sections over affine étale charts is integral if the
  source is.

## References

* [Stacks Project, Tag 086Z](https://stacks.math.columbia.edu/tag/086Z)
* [Stacks Project, Tag 086Y](https://stacks.math.columbia.edu/tag/086Y)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t v w c wC u m

namespace DCAG.FiniteAlgebraSurjectiveSystem

/-- A filtered colimit with an essentially `t`-small index is a directed colimit over a preorder in
`Type t`, whose objects and transition maps keep given properties of the objects and maps of the
diagram. -/
theorem exists_directed_of_filtered_colimit_hom {C : Type c} [Category.{wC, c} C]
    {J : Type v} [Category.{w, v} J] [IsFiltered J] [EssentiallySmall.{t} J]
    (P : C → Prop) (Q : ∀ Z Z' : C, (Z ⟶ Z') → Prop)
    (G : J ⥤ C) (M : C) (g : G ⟶ (Functor.const J).obj M)
    (hg : IsColimit (Cocone.mk M g)) (hP : ∀ j, P (G.obj j))
    (hQ : ∀ (j j' : J) (f : j ⟶ j'), Q _ _ (G.map f)) :
    ∃ (I : Type t) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (D : I ⥤ C) (φ : D ⟶ (Functor.const I).obj M) (_ : IsColimit (Cocone.mk M φ)),
      (∀ i, P (D.obj i)) ∧ ∀ (i j : I) (h : i ≤ j), Q _ _ (D.map (homOfLE h)) := by
  have : IsFiltered (SmallModel.{t} J) := IsFiltered.of_equivalence (equivSmallModel.{t} J)
  obtain ⟨α, _, hdir, hne, r, _⟩ := IsFiltered.exists_directed (SmallModel.{t} J)
  let e : SmallModel.{t} J ≌ J := (equivSmallModel.{t} J).symm
  exact ⟨α, inferInstance, hne, hdir, r ⋙ e.functor ⋙ G,
    (((Cocone.mk M g).whisker e.functor).whisker r).ι,
    (Functor.Final.isColimitWhiskerEquiv r _).symm (hg.whiskerEquivalence e),
    fun _ ↦ hP _, fun _ _ _ ↦ hQ _ _ _⟩

end DCAG.FiniteAlgebraSurjectiveSystem

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

namespace AlgebraSheaf

/-- The target of a morphism of algebra sheaves which is surjective on the sections over affine
étale charts is integral if the source is. -/
theorem IsIntegral.of_surjective_app {A C : AlgebraSheaf.{u, m} B S hS F hF} (f : A ⟶ C)
    (hf : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        Function.Surjective ((f.right.hom.app (.op U)).hom))
    (hA : A.IsIntegral) : C.IsIntegral := by
  intro U hU
  rw [← comp_algebraMap f (.op U)]
  exact RingHom.IsIntegral.trans (A.algebraMap (.op U)) ((f.right.hom.app (.op U)).hom)
    (hA U hU) (RingHom.isIntegral_of_surjective _ (hf U hU))

end AlgebraSheaf

/-! ### The system of quotients of one algebra sheaf by a growing family of ideals -/

section IdealSystem

variable {Y : AlgebraicSpaces B S hS} (ℬ : AlgebraSheaf.{u, u} B S hS Y.1 Y.2)
    {P : Type u} [SmallCategory P] (ι : P → ℬ.IdealSheaf)
    (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q)

/-- The diagram `p ↦ ℬ/ℐ_p` of quotients of an algebra sheaf by a growing family of sheaves of
ideals. -/
noncomputable def idealQuotientDiagram : P ⥤ AlgebraSheaf.{u, u} B S hS Y.1 Y.2 where
  obj p := ℬ.idealQuotient (ι p)
  map {p q} g := AlgebraSheaf.idealQuotientMapOfLE (hι p q g)
  map_id p := AlgebraSheaf.idealQuotientMapOfLE_refl (ι p) (hι p p (𝟙 p))
  map_comp {_ _ _} _ _ := (AlgebraSheaf.idealQuotientMapOfLE_comp _ _).symm

end IdealSystem

end AlgebraicGeometry.Space

end
