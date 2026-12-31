/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/LocalCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.Comparison
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily

/-!
# Open subfunctors of a representable functor on the big fppf site

Let $P$ represent a presheaf $F$ on the big fppf site over a scheme $S$. Let $G \subseteq F$ be a
subfunctor such that the element of $F(T)$ given by a morphism $T \to P$ lies in $G(T)$ if and only
if the morphism factors through an open $U \subseteq P$. Then $U$ represents $G$.

## Main definitions

* `CategoryTheory.Subfunctor.preimageIso`: the preimage of a subfunctor under an isomorphism is
  isomorphic to the subfunctor.
* `AlgebraicGeometry.BigFppfOver.openSubfunctorRepresentableBy`: the open $U$ represents $G$.

## References

* [Stacks Project, Tag 01JI](https://stacks.math.columbia.edu/tag/01JI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe w u

/-- The preimage of a subfunctor `G` of `F` under an isomorphism `F' ≅ F` is isomorphic to `G`. -/
def CategoryTheory.Subfunctor.preimageIso {C : Type*} [Category C] {F F' : C ⥤ Type w}
    (e : F' ≅ F) (G : Subfunctor F) : (G.preimage e.hom).toFunctor ≅ G.toFunctor :=
  NatIso.ofComponents (fun U ↦ ((e.app U).toEquiv.subtypeEquiv fun _ ↦ Iff.rfl).toIso) fun g ↦ by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact ConcreteCategory.congr_hom (e.hom.naturality g) x.1

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (P : BigFppfOver B S hS)
  (U : P.left.obj.Opens)

/-- A morphism `T ⟶ P` factors through the open `U` of `P` if and only if its image lies in
`U`. -/
theorem exists_comp_openSubHom_eq_iff {T : BigFppfOver B S hS} (h : T ⟶ P) :
    (∃ a, a ≫ openSubHom B S hS P U = h) ↔
      Set.range ⇑((BigFppfOver.toScheme B S hS).map h) ⊆ (U : Set P.left.obj) := by
  constructor
  · rintro ⟨a, rfl⟩ _ ⟨t, rfl⟩
    rw [← Scheme.Opens.range_ι]
    exact ⟨(BigFppfOver.toScheme B S hS).map a t, rfl⟩
  · intro h'
    let l := IsOpenImmersion.lift U.ι h.left.hom (by rwa [Scheme.Opens.range_ι])
    have hl : l ≫ U.ι = h.left.hom := IsOpenImmersion.lift_fac _ _ _
    let l' : T.left ⟶ (openSubObj B S hS P U).left := ObjectProperty.homMk l
    have hl' : l' ≫ (openSubHom B S hS P U).left = h.left := ObjectProperty.hom_ext _ hl
    refine ⟨Over.homMk l' ?_, Over.OverMorphism.ext hl'⟩
    rw [← Over.w (openSubHom B S hS P U), ← Category.assoc, hl', Over.w h]

instance instMonoOpenSubHom : Mono (openSubHom B S hS P U) where
  right_cancellation a b h := by
    refine Over.OverMorphism.ext (ObjectProperty.hom_ext _ ((cancel_mono U.ι).1 ?_))
    exact congrArg (fun c ↦ c.left.hom) h

variable {P U} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type w} (R : F.RepresentableBy P) (G : Subfunctor F)
  (hU : ∀ {T : BigFppfOver B S hS} (h : T ⟶ P), R.homEquiv h ∈ G.obj (op T) ↔
    Set.range ⇑((BigFppfOver.toScheme B S hS).map h) ⊆ (U : Set P.left.obj))

/-- **An open subfunctor of a representable functor is represented by the open subscheme that
defines it.** -/
def openSubfunctorRepresentableBy : G.toFunctor.RepresentableBy (openSubObj B S hS P U) where
  homEquiv {T} := Equiv.ofBijective
    (fun a ↦ ⟨R.homEquiv (a ≫ openSubHom B S hS P U),
      (hU _).2 ((exists_comp_openSubHom_eq_iff B S hS P U _).1 ⟨a, rfl⟩)⟩)
    ⟨fun _ _ h ↦ (cancel_mono _).1 (R.homEquiv.injective (congrArg Subtype.val h)), fun x ↦ by
      obtain ⟨a, ha⟩ := (exists_comp_openSubHom_eq_iff B S hS P U (R.homEquiv.symm x.1)).2
        ((hU _).1 (by rw [Equiv.apply_symm_apply]; exact x.2))
      exact ⟨a, Subtype.ext (by simp only [ha, Equiv.apply_symm_apply])⟩⟩
  homEquiv_comp g a := by
    refine Subtype.ext ?_
    change R.homEquiv ((g ≫ a) ≫ _) = F.map g.op (R.homEquiv (a ≫ _))
    rw [Category.assoc, R.homEquiv_comp]

/-- The element of `F` given by a `T`-point of the open `U`. -/
theorem openSubfunctorRepresentableBy_homEquiv_coe {T : BigFppfOver B S hS}
    (a : T ⟶ openSubObj B S hS P U) :
    ((openSubfunctorRepresentableBy B S hS R G hU).homEquiv a).1 =
      R.homEquiv (a ≫ openSubHom B S hS P U) :=
  rfl

end AlgebraicGeometry.BigFppfOver

end
