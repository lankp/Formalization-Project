/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineQuasicoherentEffective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebraObj
public import SchemeTheory.Descent.AffineQuasicoherentHoms
public import SchemeTheory.Descent.DescentBaseChangeMate

/-!
# Descent of quasi-coherent modules along a faithfully flat morphism of affine schemes

Let `φ : R ⟶ S` be a faithfully flat ring homomorphism. A descent datum for quasi-coherent modules
relative to `Spec φ` gives a coalgebra `A ⟶ (Spec φ)^* (Spec φ)_* A`, and such a coalgebra comes
from a quasi-coherent module on `Spec R`. Hence the descent datum is effective.

## Main definitions

* `DCAG.Descent.coalgebraPullbackQcoh`: a coalgebra on a quasi-coherent module, as a coalgebra in
  the category of quasi-coherent modules.
* `DCAG.Descent.affineTransition`: the transition morphism of a descent datum over the self-product
  of `Spec φ` given by a pushout square of rings.
* `DCAG.Descent.IsTransposedCocycleAt`: the cocycle condition for a coalgebra map.

## Main results

* `DCAG.Descent.exists_iso_pullback_of_coalgebra`: a coalgebra on a quasi-coherent module comes from
  a quasi-coherent module on `Spec R`.
* `DCAG.Descent.exists_isTransposeOf_scheme` and `DCAG.Descent.isTransposedCocycle_scheme`: the
  coalgebra map of a descent datum exists and satisfies the cocycle condition.
* `DCAG.Descent.isEffective_of_faithfullyFlat_affine`: descent data for quasi-coherent modules
  relative to `Spec φ` are effective.

## Implementation notes

The statements on schemes are for a variable morphism `g`: for `g = Spec φ` the check that the two
forms of the inverse image agree is slow.

## References

* [Stacks Project, Tag 023S](https://stacks.math.columbia.edu/tag/023S)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe t u

namespace DCAG.Descent

open DCAG.AlgebraicGeometry.ModuleDescentBaseChange

/-- A quasi-coherent descent datum isomorphic to the canonical descent datum of a quasi-coherent
module on the base is effective. -/
theorem isEffective_of_descentDataIso {ι : Type t} {T : Scheme.{u}} {X : ι → Scheme.{u}}
    {f : ∀ i, X i ⟶ T} (D : QuasicoherentDescentData f)
    (M : (SheafOfModules.isQuasicoherent T.ringCatSheaf).FullSubcategory)
    (e : (modulePullbackPseudofunctor.toDescentData f).obj M.obj ≅ D.obj) : D.IsEffective :=
  ⟨M, ⟨ObjectProperty.isoMk _ e⟩⟩

/-- Let `a : A ⟶ g^* g_* A` be the transpose of a transition morphism `θ` on a self-product of
`g`. If `a` and `θ` satisfy the cocycle condition, then `a` is coassociative. -/
theorem coassoc_of_descentDataCoassoc_scheme {T Y : Scheme.{u}} {g : Y ⟶ T}
    (sq : ChosenPullback g g) {A : Y.Modules}
    {θ : (Scheme.Modules.pullback sq.p₁).obj A ⟶ (Scheme.Modules.pullback sq.p₂).obj A}
    {a : A ⟶ (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward g).obj A)}
    (ha : Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor) sq
      (Scheme.Modules.pullbackPushforwardAdjunction g) a θ)
    (hiso : IsIso ((Pseudofunctor.descentBaseChange (F := modulePullbackPseudofunctor) sq
      (Scheme.Modules.pullbackPushforwardAdjunction g)
      (Scheme.Modules.pullbackPushforwardAdjunction sq.p₁)).app
        ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward g).obj A))))
    (hco : (Scheme.Modules.pullback sq.p₁).map a ≫
        Pseudofunctor.descentSquareApp (F := modulePullbackPseudofunctor) sq
          ((Scheme.Modules.pushforward g).obj A) =
      θ ≫ (Scheme.Modules.pullback sq.p₂).map a) :
    a ≫ (Scheme.Modules.pullback g).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
          ((Scheme.Modules.pushforward g).obj A)) =
      a ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward g).map a) :=
  Pseudofunctor.coassoc_of_descentDataCoassoc (F := modulePullbackPseudofunctor) sq
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (Scheme.Modules.pullbackPushforwardAdjunction sq.p₁) ha rfl hiso hco

/-- The cocycle condition for a morphism `a : A ⟶ g^* g_* A` and a transition morphism `θ` on a
self-product of `g` with projections `p₁` and `p₂`: the morphism `p₁^* a`, followed by
`p₁^* g^* g_* A ≅ p₂^* g^* g_* A`, is `θ` followed by `p₂^* a`. -/
def IsTransposedCocycleAt {T Y : Scheme.{u}} {g : Y ⟶ T} (sq : ChosenPullback g g)
    {A : Y.Modules}
    (θ : (Scheme.Modules.pullback sq.p₁).obj A ⟶ (Scheme.Modules.pullback sq.p₂).obj A)
    (a : A ⟶ (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward g).obj A)) : Prop :=
  (Scheme.Modules.pullback sq.p₁).map a ≫
      Pseudofunctor.descentSquareApp (F := modulePullbackPseudofunctor) sq
        ((Scheme.Modules.pushforward g).obj A) =
    θ ≫ (Scheme.Modules.pullback sq.p₂).map a

/-- The transpose of the transition morphism of a descent datum relative to one morphism `g`
satisfies the cocycle condition, if the base-change morphisms of the self-products of `g` and of
its first projection are isomorphisms. -/
theorem isTransposedCocycle_scheme {T Y : Scheme.{u}} {g : Y ⟶ T} (sq : ChosenPullback g g)
    {k : sq.pullback ⟶ Y} (hk : k = sq.p₁) (sq' : ChosenPullback k k)
    {ι : Type t} [Unique ι] (D : modulePullbackPseudofunctor.DescentData (fun _ : ι ↦ g))
    {A : Y.Modules} (hA : A = D.obj default)
    {θ : (Scheme.Modules.pullback sq.p₁).obj A ⟶ (Scheme.Modules.pullback sq.p₂).obj A}
    {a : A ⟶ (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward g).obj A)}
    (ha : Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor) sq
      (Scheme.Modules.pullbackPushforwardAdjunction g) a θ)
    (hθ : HEq θ (D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂))
    (h₁ : IsIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
      (sq.hp₂.trans sq.hp₁.symm)).app A))
    (h₂ : IsIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
      (sq'.hp₂.trans sq'.hp₁.symm)).app ((Scheme.Modules.pullback sq.p₂).obj A))) :
    IsTransposedCocycleAt sq θ a := by
  rw [IsTransposedCocycleAt]
  subst hA
  subst hk
  obtain rfl := eq_of_heq hθ
  refine Pseudofunctor.descentDataCoassoc_of_isTransposeOf sq
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (Scheme.Modules.pullbackPushforwardAdjunction sq.p₁) sq'
    (Scheme.Modules.pullbackPushforwardAdjunction sq'.p₁) D ?_ ?_ ?_
  · exact ha
  · rw [descentBaseChange_eq_baseChangeNatTrans]
    exact h₁
  · rw [descentBaseChange_eq_baseChangeNatTrans]
    exact h₂

/-- The transition morphism of a descent datum relative to one morphism `g` has a transpose
`A ⟶ g^* g_* A`, if the base-change morphism of the self-product of `g` is an isomorphism. -/
theorem exists_isTransposeOf_scheme {T Y : Scheme.{u}} {g : Y ⟶ T} (sq : ChosenPullback g g)
    {ι : Type t} [Unique ι] (D : modulePullbackPseudofunctor.DescentData (fun _ : ι ↦ g))
    {A : Y.Modules} (hA : A = D.obj default)
    {θ : (modulePullbackPseudofunctor.map sq.p₁.op.toLoc).toFunctor.obj A ⟶
      (modulePullbackPseudofunctor.map sq.p₂.op.toLoc).toFunctor.obj A}
    (hθ : HEq θ (D.hom (i₁ := default) (i₂ := default) sq.p sq.p₁ sq.p₂ sq.hp₁ sq.hp₂))
    (h₁ : IsIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans
      (sq.hp₂.trans sq.hp₁.symm)).app A)) :
    ∃ a : A ⟶ (modulePullbackPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((Scheme.Modules.pushforward g).obj A),
      Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor) sq
        (Scheme.Modules.pullbackPushforwardAdjunction g) a θ := by
  subst hA
  obtain rfl := eq_of_heq hθ
  have hiso : IsIso ((Pseudofunctor.descentBaseChange (F := modulePullbackPseudofunctor) sq
      (Scheme.Modules.pullbackPushforwardAdjunction g)
      (Scheme.Modules.pullbackPushforwardAdjunction sq.p₁)).app (D.obj default)) := by
    rwa [descentBaseChange_eq_baseChangeNatTrans]
  exact Pseudofunctor.exists_isTransposeOf sq
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (Scheme.Modules.pullbackPushforwardAdjunction sq.p₁) D

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- The counit of the adjunction on quasi-coherent modules is that of the adjunction on sheaves
of modules. -/
@[simp]
lemma counit_pullbackQcohAdjunction_app_hom
    (M : (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).FullSubcategory) :
    ((pullbackQcohAdjunction φ).counit.app M).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app M.obj := by
  refine (Adjunction.map_restrictFullyFaithful_counit_app
    (L := pullbackQcoh φ) (R := pushforwardQcoh φ)
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
    (Functor.FullyFaithful.ofFullyFaithful
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).ι)
    (Functor.FullyFaithful.ofFullyFaithful
      (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).ι)
    (Iso.refl _) (Iso.refl _) M).trans ?_
  simp only [Iso.refl_inv, NatTrans.id_app]
  refine (Category.id_comp _).trans ?_
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id
    (Scheme.Modules.pullback (Spec.map φ)) _)).trans (Category.id_comp _)

/-- A coalgebra for `(Spec φ)^* ⊣ (Spec φ)_*` on a quasi-coherent module, as a coalgebra in the
category of quasi-coherent modules. -/
noncomputable def coalgebraPullbackQcoh (A : (Spec S).Modules) [A.IsQuasicoherent]
    (a : A ⟶ (Scheme.Modules.pullback (Spec.map φ)).obj
      ((Scheme.Modules.pushforward (Spec.map φ)).obj A))
    (hcounit : a ≫ (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app A =
      𝟙 A)
    (hcoassoc : a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
            ((Scheme.Modules.pushforward (Spec.map φ)).obj A)) =
        a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.pushforward (Spec.map φ)).map a)) :
    (pullbackQcohAdjunction φ).toComonad.Coalgebra where
  A := ⟨A, ‹A.IsQuasicoherent›⟩
  a := ObjectProperty.homMk a
  counit := by
    apply ObjectProperty.hom_ext
    change a ≫ ((pullbackQcohAdjunction φ).counit.app ⟨A, ‹A.IsQuasicoherent›⟩).hom = 𝟙 A
    rwa [counit_pullbackQcohAdjunction_app_hom]
  coassoc := by
    apply ObjectProperty.hom_ext
    change a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
          ((pullbackQcohAdjunction φ).unit.app
            ((pushforwardQcoh φ).obj ⟨A, ‹A.IsQuasicoherent›⟩)).hom =
      a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
        ((Scheme.Modules.pushforward (Spec.map φ)).map a)
    rwa [unit_pullbackQcohAdjunction_app_hom]

/-- Let `φ` be faithfully flat and let `a` be a coalgebra map on a quasi-coherent module `A` on
`Spec S`. Then there are a quasi-coherent module `M` on `Spec R` and an isomorphism
`(Spec φ)^* M ≅ A` of coalgebras. -/
theorem exists_iso_pullback_of_coalgebra (hφ : φ.hom.FaithfullyFlat)
    (A : (Spec S).Modules) [A.IsQuasicoherent]
    (a : A ⟶ (Scheme.Modules.pullback (Spec.map φ)).obj
      ((Scheme.Modules.pushforward (Spec.map φ)).obj A))
    (hcounit : a ≫ (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app A =
      𝟙 A)
    (hcoassoc : a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
            ((Scheme.Modules.pushforward (Spec.map φ)).obj A)) =
        a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.pushforward (Spec.map φ)).map a)) :
    ∃ (M : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory)
      (e : (Scheme.Modules.pullback (Spec.map φ)).obj M.obj ≅ A),
      (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M.obj) ≫
        (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.pushforward (Spec.map φ)).map e.hom) = e.hom ≫ a := by
  have := isEquivalence_comparison_pullbackQcohAdjunction φ hφ
  obtain ⟨M, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := Comonad.comparison (pullbackQcohAdjunction φ))
    (coalgebraPullbackQcoh φ A a hcounit hcoassoc)
  refine ⟨M, (ObjectProperty.ι _).mapIso
    ((pullbackQcohAdjunction φ).toComonad.forget.mapIso i), ?_⟩
  have hh := congrArg InducedCategory.Hom.hom i.hom.h
  change (Scheme.Modules.pullback (Spec.map φ)).map ((pullbackQcohAdjunction φ).unit.app M).hom ≫
      (Scheme.Modules.pullback (Spec.map φ)).map
        ((Scheme.Modules.pushforward (Spec.map φ)).map i.hom.f.hom) =
    i.hom.f.hom ≫ a at hh
  rwa [unit_pullbackQcohAdjunction_app_hom] at hh

/-- The version of `exists_iso_pullback_of_coalgebra` for the inverse image given by the
pseudofunctor of pullbacks. -/
theorem exists_iso_pullback_of_coalgebra' (hφ : φ.hom.FaithfullyFlat)
    (A : (Spec S).Modules) [A.IsQuasicoherent]
    (a : A ⟶ (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
      ((Scheme.Modules.pushforward (Spec.map φ)).obj A))
    (hcounit : a ≫ (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app A =
      𝟙 A)
    (hcoassoc : a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
            ((Scheme.Modules.pushforward (Spec.map φ)).obj A)) =
        a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
          ((Scheme.Modules.pushforward (Spec.map φ)).map a)) :
    ∃ (M : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory)
      (e : (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj M.obj ≅ A),
      (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M.obj) ≫
        (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.map
          ((Scheme.Modules.pushforward (Spec.map φ)).map e.hom) = e.hom ≫ a :=
  exists_iso_pullback_of_coalgebra φ hφ A a hcounit hcoassoc

section Affine

variable {P : CommRingCat.{u}} {ψ₁ ψ₂ : S ⟶ P} (hpc : IsPushout φ φ ψ₁ ψ₂)
  {ι : Type t} [Unique ι] (D : QuasicoherentDescentData (fun _ : ι ↦ Spec.map φ))

/-- The transition morphism of a descent datum relative to `Spec φ`, over the self-product given
by a pushout square of rings. -/
noncomputable abbrev affineTransition :
    (modulePullbackPseudofunctor.map (specChosenPullback hpc).p₁.op.toLoc).toFunctor.obj
        (D.component default) ⟶
      (modulePullbackPseudofunctor.map (specChosenPullback hpc).p₂.op.toLoc).toFunctor.obj
        (D.component default) :=
  D.obj.hom (i₁ := default) (i₂ := default) (specChosenPullback hpc).p
    (specChosenPullback hpc).p₁ (specChosenPullback hpc).p₂ (specChosenPullback hpc).hp₁
    (specChosenPullback hpc).hp₂

/-- The cocycle condition for the transition morphism `affineTransition` and a morphism on the
module of the descent datum. -/
def IsTransposedCocycle
    (a : D.component default ⟶
      (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default))) : Prop :=
  IsTransposedCocycleAt (specChosenPullback hpc) (affineTransition φ hpc D) a

/-- The transpose of the transition morphism of a descent datum is counital. -/
theorem counit_affine
    (a : D.component default ⟶
      (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default)))
    (ha : Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor)
      (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)) a
      (affineTransition φ hpc D)) :
    a ≫ (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app
      (D.component default) = 𝟙 (D.component default) :=
  Pseudofunctor.counit_of_descentData (F := modulePullbackPseudofunctor)
    (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
    D.obj ha

/-- The transpose of the transition morphism of a descent datum is coassociative, if it satisfies
the cocycle condition. -/
theorem coassoc_affine
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w]))
    (a : D.component default ⟶
      (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default)))
    (ha : Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor)
      (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)) a
      (affineTransition φ hpc D))
    (hco : IsTransposedCocycle φ hpc D a) :
    a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
          ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default))) =
      a ≫ (Scheme.Modules.pullback (Spec.map φ)).map
        ((Scheme.Modules.pushforward (Spec.map φ)).map a) := by
  have hqpf : ((Scheme.Modules.pushforward (Spec.map φ)).obj
      (D.component default)).IsQuasicoherent :=
    isQuasicoherent_pushforward_specMap φ (D.component default)
  have hqpb : ((Scheme.Modules.pullback (Spec.map φ)).obj
      ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default))).IsQuasicoherent :=
    isQuasicoherent_pullback_specMap φ _
  exact coassoc_of_descentDataCoassoc_scheme (specChosenPullback hpc) ha
    (isIso_descentBaseChange_specMap hpc hp ((Scheme.Modules.pullback (Spec.map φ)).obj
      ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default)))) hco

/-- If the transition morphism of `D` has a transpose that satisfies the cocycle condition, then
`D` is isomorphic to the descent datum of a quasi-coherent module on `Spec R`. -/
theorem exists_isQuasicoherent_descentDataIso (hφ : φ.hom.FaithfullyFlat)
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w]))
    (a : D.component default ⟶
      (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default)))
    (ha : Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor)
      (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)) a
      (affineTransition φ hpc D))
    (hco : IsTransposedCocycle φ hpc D a) :
    ∃ M : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory,
      Nonempty ((modulePullbackPseudofunctor.toDescentData
        (fun _ : ι ↦ Spec.map φ)).obj M.obj ≅ D.obj) := by
  obtain ⟨M, e, heq⟩ := exists_iso_pullback_of_coalgebra' φ hφ (D.component default) a
    (counit_affine φ hpc D a ha) (coassoc_affine φ hpc D hp a ha hco)
  exact ⟨M, ⟨Pseudofunctor.descentDataIsoOfCoalgebraIso (F := modulePullbackPseudofunctor)
    (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
    (Scheme.Modules.pullbackPushforwardAdjunction (specChosenPullback hpc).p₁) ha e heq⟩⟩

/-- If the transition morphism of `D` has a transpose that satisfies the cocycle condition, then
`D` is effective. -/
theorem isEffective_of_isTransposedCocycle (hφ : φ.hom.FaithfullyFlat)
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w]))
    (a : D.component default ⟶
      (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default)))
    (ha : Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor)
      (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)) a
      (affineTransition φ hpc D))
    (hco : IsTransposedCocycle φ hpc D a) : D.IsEffective := by
  obtain ⟨M, ⟨e⟩⟩ := exists_isQuasicoherent_descentDataIso φ hpc D hφ hp a ha hco
  exact isEffective_of_descentDataIso D M e

/-- The transpose of the transition morphism of a descent datum relative to `Spec φ` satisfies
the cocycle condition. -/
theorem isTransposedCocycle
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w]))
    (a : D.component default ⟶
      (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default)))
    (ha : Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor)
      (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)) a
      (affineTransition φ hpc D)) :
    IsTransposedCocycle φ hpc D a := by
  let _i : Algebra S P := ψ₁.hom.toAlgebra
  have hofHom : CommRingCat.ofHom (algebraMap S P) = ψ₁ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  have hpc' : IsPushout ψ₁ ψ₁
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : P →+* P ⊗[S] P))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : P →+* P ⊗[S] P)) := by
    have h := (CommRingCat.isPushout_tensorProduct S P P).flip
    rwa [hofHom] at h
  exact isTransposedCocycle_scheme (specChosenPullback hpc) rfl (specChosenPullback hpc')
    D.obj rfl ha HEq.rfl
    (DCAG.AlgebraicGeometry.ModuleBaseChange.isIso_baseChangeNatTrans_specMap hpc.w.symm hp
      (D.component default))
    (@DCAG.AlgebraicGeometry.ModuleBaseChange.isIso_baseChangeNatTrans_specMap _ _ _ _ _ _ _ _
      hpc'.w.symm MilnorPatching.tensorPushout
      ((Scheme.Modules.pullback (Spec.map ψ₂)).obj (D.component default))
      (isQuasicoherent_pullback_specMap ψ₂ _))

/-- If the transition morphism of `D` has a transpose, then `D` is effective. -/
theorem isEffective_of_isTransposeOf (hφ : φ.hom.FaithfullyFlat)
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w]))
    (a : D.component default ⟶
      (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default)))
    (ha : Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor)
      (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)) a
      (affineTransition φ hpc D)) : D.IsEffective :=
  isEffective_of_isTransposedCocycle φ hpc D hφ hp a ha (isTransposedCocycle φ hpc D hp a ha)

/-- The transition morphism of a descent datum relative to `Spec φ` has a transpose. -/
theorem exists_isTransposeOf_affine
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w])) :
    ∃ a : D.component default ⟶
        (modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj
          ((Scheme.Modules.pushforward (Spec.map φ)).obj (D.component default)),
      Pseudofunctor.IsTransposeOf (F := modulePullbackPseudofunctor)
        (specChosenPullback hpc) (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)) a
        (affineTransition φ hpc D) :=
  exists_isTransposeOf_scheme (specChosenPullback hpc) D.obj rfl HEq.rfl
    (DCAG.AlgebraicGeometry.ModuleBaseChange.isIso_baseChangeNatTrans_specMap hpc.w.symm hp
      (D.component default))

/-- Let `φ` be a faithfully flat ring homomorphism. Every descent datum for quasi-coherent
modules relative to `Spec φ` is effective. -/
theorem isEffective_of_faithfullyFlat_affine (hφ : φ.hom.FaithfullyFlat)
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w])) : D.IsEffective := by
  obtain ⟨a, ha⟩ := exists_isTransposeOf_affine φ hpc D hp
  exact isEffective_of_isTransposeOf φ hpc D hφ hp a ha

end Affine

end DCAG.Descent

end
