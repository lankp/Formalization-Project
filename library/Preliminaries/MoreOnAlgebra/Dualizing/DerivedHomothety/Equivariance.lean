/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomothety/Equivariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.AdjunctionCoherence
public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeExtendScalarsLift
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport

/-!
# Naturality of the derived Hom isomorphisms

Let `R` be a commutative ring and `ω` an object of `D(R)`. The morphisms `X ⟶ ω` are the morphisms
from the unit to `RHom_R(X, ω)`, naturally in `X`. If `ω` is represented by a bounded below complex
`I` of injectives and `X` by `L`, the isomorphism of `RHom_R(X, ω)` with the Hom complex of `L` and
`I` is natural in `L`.

## Main definitions

* `Dualizing.homUnitAddEquiv`: the first isomorphism.

## Main results

* `Dualizing.homUnitAddEquiv_naturality`: it is natural.
* `Dualizing.derivedInternalHomModelIso₂_naturality_left`: the second isomorphism is natural.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex
open CochainComplex.DerivedTensor (scalarLiftFunctor)

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe u v w

section Unit

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (d : DCAG.DerivedHom.DerivedHomAdjunction R)

/-- The composition with an isomorphism of the source, as an additive isomorphism. -/
def precompAddEquiv {C : Type*} [Category C] [Preadditive C] {X Y : C} (e : X ≅ Y) (Z : C) :
    (Y ⟶ Z) ≃+ (X ⟶ Z) where
  toFun f := e.hom ≫ f
  invFun g := e.inv ≫ g
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

variable (one : DerivedCategory (ModuleCat.{v} R))
    (lam : ∀ K : DerivedCategory (ModuleCat.{v} R), d.tensor.obj (one, K) ≅ K)

/-- The morphisms `X ⟶ ω` are the morphisms from the unit to `RHom(X, ω)`. -/
def homUnitAddEquiv (ω X : DerivedCategory (ModuleCat.{v} R)) :
    (one ⟶ d.hom.obj (Opposite.op X, ω)) ≃+ (X ⟶ ω) :=
  (d.homEquiv one X ω).trans (precompAddEquiv (lam X).symm ω)

/-- The isomorphism `homUnitAddEquiv` is natural in `X`. -/
theorem homUnitAddEquiv_naturality
    (hlam : DCAG.DerivedHom.DerivedHomAdjunction.IsUnitorNatural d one lam)
    (ω : DerivedCategory (ModuleCat.{v} R))
    {X X' : DerivedCategory (ModuleCat.{v} R)} (ψ : X' ⟶ X)
    (α : one ⟶ d.hom.obj (Opposite.op X, ω)) :
    homUnitAddEquiv d one lam ω X'
        (α ≫ d.hom.map ((ψ.op, 𝟙 ω) : (Opposite.op X, ω) ⟶ (Opposite.op X', ω))) =
      ψ ≫ homUnitAddEquiv d one lam ω X α := by
  have hn : d.tensor.map ((𝟙 one, ψ) : (one, X') ⟶ (one, X)) ≫ (lam X).hom =
      (lam X').hom ≫ ψ := hlam ψ
  have hn' : (lam X').inv ≫ d.tensor.map ((𝟙 one, ψ) : (one, X') ⟶ (one, X)) =
      ψ ≫ (lam X).inv :=
    (CommSq.vert_inv ⟨hn⟩).w.symm
  change (lam X').inv ≫ d.homEquiv one X' ω _ = ψ ≫ (lam X).inv ≫ d.homEquiv one X ω α
  rw [d.homEquiv_dinaturality ψ α, ← Category.assoc, hn', Category.assoc]

end Unit

section PreComp

variable (Rr : Type*) [Ring Rr] {C : Type*} [Category C] [Preadditive C] [Linear Rr C]

/-- The compositions with a morphism of the source and with one of the target of a Hom complex
commute. -/
theorem precomp_postcomp_comm (L' L M M' : CochainComplex C ℤ) (g : L' ⟶ L) (h : M ⟶ M') :
    DCAG.HomComplex.TensorHomMap.postcomp Rr L M M' h ≫
        DCAG.HomComplex.TensorHomMap.precomp Rr L' L M' g =
      DCAG.HomComplex.TensorHomMap.precomp Rr L' L M g ≫
        DCAG.HomComplex.TensorHomMap.postcomp Rr L' M M' h := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
  change Cochain.comp (Cochain.ofHom g)
      (Cochain.comp z (Cochain.ofHom h) (add_zero n)) (zero_add n) =
    Cochain.comp (Cochain.comp (Cochain.ofHom g) z (zero_add n)) (Cochain.ofHom h) (add_zero n)
  exact (Cochain.comp_assoc_of_first_is_zero_cochain (Cochain.ofHom g) z
    (Cochain.ofHom h) (add_zero n)).symm

end PreComp

section Congr

variable {R : Type u} [CommRing R]

/-- The isomorphism of Hom complexes given by isomorphisms of both variables is natural in the
first. -/
theorem homComplexCongrIso₂_naturality_left
    {I₁ I₁' J₁ J₁' I₂ J₂ : CochainComplex (ModuleCat.{v} R) ℤ}
    (e₁ : I₁ ≅ J₁) (e₁' : I₁' ≅ J₁') (e₂ : I₂ ≅ J₂)
    (p : I₁' ⟶ I₁) (q : J₁' ⟶ J₁) (hpq : e₁'.hom ≫ q = p ≫ e₁.hom) :
    DCAG.HomComplex.TensorHomMap.precomp R I₁' I₁ I₂ p ≫ (homComplexCongrIso₂ e₁' e₂).hom =
      (homComplexCongrIso₂ e₁ e₂).hom ≫ DCAG.HomComplex.TensorHomMap.precomp R J₁' J₁ J₂ q := by
  have hqp : q ≫ e₁.inv = e₁'.inv ≫ p :=
    (CommSq.vert_inv (g := e₁') (h := e₁) ⟨hpq.symm⟩).w
  dsimp only [homComplexCongrIso₂, Iso.trans_hom]
  rw [← Category.assoc, ← DCAG.HomComplex.TensorHomMap.precomp_comp, ← hqp,
    DCAG.HomComplex.TensorHomMap.precomp_comp,
    Category.assoc, Category.assoc, ← precomp_postcomp_comm]

end Congr

section RestrictNat

variable {R : Type u} [CommRing R]

/-- The isomorphism of a Hom complex with that of the restrictions of scalars along an isomorphism
of rings is natural in the first variable. -/
theorem homComplexRestrictScalarsIso₂_naturality_left
    {S : Type w} [CommRing S] (e : S ≃+* R) {I I' J : CochainComplex (ModuleCat.{v} R) ℤ}
    (a : I' ⟶ I) :
    ((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (DCAG.HomComplex.TensorHomMap.precomp R I' I J a) ≫
        (homComplexRestrictScalarsIso₂ e I' J).hom =
      (homComplexRestrictScalarsIso₂ e I J).hom ≫
        DCAG.HomComplex.TensorHomMap.precomp S
          (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I')
          (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I)
          (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj J)
          (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).map a) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
  dsimp only [homComplexRestrictScalarsIso₂]
  change Cochain.map (Cochain.comp (Cochain.ofHom a) z (zero_add n))
      (ModuleCat.restrictScalars.{v} e.toRingHom) =
    Cochain.comp
      (Cochain.ofHom (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).map a))
      (Cochain.map z (ModuleCat.restrictScalars.{v} e.toRingHom)) (zero_add n)
  have h1 : Cochain.map (Cochain.ofHom a) (ModuleCat.restrictScalars.{v} e.toRingHom) =
      Cochain.ofHom (((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).map a) :=
    Cochain.map_ofHom I' I a (ModuleCat.restrictScalars.{v} e.toRingHom)
  exact (Cochain.map_comp J (Cochain.ofHom a) z (zero_add n)
      (ModuleCat.restrictScalars.{v} e.toRingHom)).trans
    (congrArg (fun w ↦ Cochain.comp w
      (Cochain.map z (ModuleCat.restrictScalars.{v} e.toRingHom)) (zero_add n)) h1)

end RestrictNat

section Model

variable {R : Type u} [CommRing R]

/-- The Hom complex as a functor of two variables sends a morphism of the first variable to the
composition with it. -/
theorem homComplexFunctorMapPair {S : Type w} [CommRing S]
    (LS LS' J : CochainComplex (ModuleCat.{w} S) ℤ) (a : LS' ⟶ LS) :
    (DCAG.DerivedHom.Model.homComplexFunctor S).map
        (CategoryTheory.Prod.mkHom (Quiver.Hom.op a) (𝟙 J)) =
      DCAG.HomComplex.TensorHomMap.precomp S LS' LS J a := by
  dsimp only [DCAG.DerivedHom.Model.homComplexFunctor, CategoryTheory.Prod.mkHom,
    Quiver.Hom.unop_op]
  rw [DCAG.HomComplex.TensorHomMap.postcomp_id, Category.comp_id]

variable (R)

/-- The restriction of scalars from `ULift R` to `R`. It is an abbreviation, since it is a case of
`ModuleCat.restrictScalars`. -/
abbrev scalarsDown : ModuleCat.{max u v} (ULift.{max u v} R) ⥤ ModuleCat.{max u v} R :=
  ModuleCat.restrictScalars.{max u v}
    (ULift.ringEquiv : ULift.{max u v} R ≃+* R).symm.toRingHom

variable {R}

/-- The lift of scalars from `R` to `ULift R`, on complexes. It is an abbreviation, since it is a
functor of Mathlib. -/
private abbrev liftComplexes (R : Type u) [CommRing R] :
    CochainComplex (ModuleCat.{max u v} R) ℤ ⥤
      CochainComplex (ModuleCat.{max u v} (ULift.{max u v} R)) ℤ :=
  (scalarLiftFunctor.{u, v} R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The lift of scalars of a bounded below complex of injectives is K-injective. -/
private theorem isKInjective_liftComplexes (I : CochainComplex (ModuleCat.{max u v} R) ℤ) (a : ℤ)
    (hGE : I.IsStrictlyGE a) (hInj : ∀ i, Injective (I.X i)) :
    ((liftComplexes.{u, v} R).obj I).IsKInjective := by
  have : ((liftComplexes.{u, v} R).obj I).IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ Functor.map_isZero (scalarLiftFunctor.{u, v} R)
      ((CochainComplex.isStrictlyGE_iff I a).mp hGE i hi)
  have (i : ℤ) : Injective (((liftComplexes.{u, v} R).obj I).X i) :=
    inferInstanceAs (Injective ((scalarLiftFunctor.{u, v} R).obj (I.X i)))
  exact CochainComplex.isKInjective_of_injective _ a

/-- The isomorphism of derived Hom over `ULift R` with the Hom complex is natural in the first
variable. -/
private theorem homModelIso_liftComplexes_naturality
    {X X' : DerivedCategory (ModuleCat.{max u v} R)}
    {L L' : CochainComplex (ModuleCat.{max u v} R) ℤ}
    (eL : X ≅ DerivedCategory.Q.obj L) (eL' : X' ≅ DerivedCategory.Q.obj L')
    (g : L' ⟶ L) (φ : X' ⟶ X) (hφ : φ ≫ eL.hom = eL'.hom ≫ DerivedCategory.Q.map g)
    (I : CochainComplex (ModuleCat.{max u v} R) ℤ)
    [((liftComplexes.{u, v} R).obj I).IsKInjective] :
    let Λ := scalarLiftFunctor.{u, v} R
    (DCAG.DerivedHom.DerivedInternalHom.Model.hom (ULift.{max u v} R)).map
          (CategoryTheory.Prod.mkHom (Λ.mapDerivedCategory.map φ).op
            (Λ.mapDerivedCategory.map (𝟙 (DerivedCategory.Q.obj I)))) ≫
        (DCAG.DerivedHom.BaseChange.homModelIso _ _
          (Λ.mapDerivedCategory.mapIso eL' ≪≫ Λ.mapDerivedCategoryFactors.app L')
          (Λ.mapDerivedCategoryFactors.app I)).hom =
      (DCAG.DerivedHom.BaseChange.homModelIso _ _
          (Λ.mapDerivedCategory.mapIso eL ≪≫ Λ.mapDerivedCategoryFactors.app L)
          (Λ.mapDerivedCategoryFactors.app I)).hom ≫
        DerivedCategory.Q.map (DCAG.HomComplex.TensorHomMap.precomp (ULift.{max u v} R) _ _ _
          ((liftComplexes.{u, v} R).map g)) := by
  intro Λ
  have hg : Λ.mapDerivedCategory.map φ ≫
        (Λ.mapDerivedCategory.map eL.hom ≫ (Λ.mapDerivedCategoryFactors.app L).hom) =
      (Λ.mapDerivedCategory.map eL'.hom ≫ (Λ.mapDerivedCategoryFactors.app L').hom) ≫
        DerivedCategory.Q.map ((liftComplexes.{u, v} R).map g) := by
    rw [← Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (Λ.mapDerivedCategory.map eL'.hom ≫ ·)
      (Λ.mapDerivedCategoryFactors.hom.naturality g)
  have hh : Λ.mapDerivedCategory.map (𝟙 (DerivedCategory.Q.obj I)) ≫
        (Λ.mapDerivedCategoryFactors.app I).hom =
      (Λ.mapDerivedCategoryFactors.app I).hom ≫
        DerivedCategory.Q.map (𝟙 ((liftComplexes.{u, v} R).obj I)) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  have h := DCAG.DerivedHom.BaseChange.homModelIso_naturality
    (Λ.mapDerivedCategory.mapIso eL ≪≫ Λ.mapDerivedCategoryFactors.app L)
    (Λ.mapDerivedCategory.mapIso eL' ≪≫ Λ.mapDerivedCategoryFactors.app L')
    (Λ.mapDerivedCategoryFactors.app I) (Λ.mapDerivedCategoryFactors.app I)
    ((liftComplexes.{u, v} R).map g) (𝟙 _) (Λ.mapDerivedCategory.map φ) _ hg hh
  rwa [homComplexFunctorMapPair] at h

/-- Let the bounded below complex `I` of injectives represent `ω`, let `L` and `L'` represent `X`
and `X'`, and let `g : L' ⟶ L` represent `φ : X' ⟶ X`. The isomorphisms of `RHom_R(X, ω)` and
`RHom_R(X', ω)` with the Hom complexes carry the map given by `φ` to the composition with `g`. -/
theorem derivedInternalHomModelIso₂_naturality_left
    {X X' : DerivedCategory (ModuleCat.{max u v} R)}
    {L L' : CochainComplex (ModuleCat.{max u v} R) ℤ}
    (eL : X ≅ DerivedCategory.Q.obj L) (eL' : X' ≅ DerivedCategory.Q.obj L')
    (g : L' ⟶ L) (φ : X' ⟶ X) (hφ : φ ≫ eL.hom = eL'.hom ≫ DerivedCategory.Q.map g)
    (I : CochainComplex (ModuleCat.{max u v} R) ℤ) (a : ℤ)
    (hGE : I.IsStrictlyGE a) (hInj : ∀ i, Injective (I.X i)) :
    (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v} R).map
          ((φ.op, 𝟙 (DerivedCategory.Q.obj I)) :
            (Opposite.op X, DerivedCategory.Q.obj I) ⟶
              (Opposite.op X', DerivedCategory.Q.obj I)) ≫
        (derivedInternalHomModelIso₂.{u, v} L' eL' I a hGE hInj).hom =
      (derivedInternalHomModelIso₂.{u, v} L eL I a hGE hInj).hom ≫
        DerivedCategory.Q.map (DCAG.HomComplex.TensorHomMap.precomp R L' L I g) := by
  have := isKInjective_liftComplexes.{u, v} I a hGE hInj
  have h₁ := congrArg (scalarsDown.{u, v} R).mapDerivedCategory.map
    (homModelIso_liftComplexes_naturality.{u, v} eL eL' g φ hφ I)
  simp only [Functor.map_comp] at h₁
  have h₂ := (scalarsDown.{u, v} R).mapDerivedCategoryFactors.hom.naturality
    (DCAG.HomComplex.TensorHomMap.precomp (ULift.{max u v} R)
      ((liftComplexes.{u, v} R).obj L')
      ((liftComplexes.{u, v} R).obj L)
      ((liftComplexes.{u, v} R).obj I)
      ((liftComplexes.{u, v} R).map g))
  have h₃ := congrArg DerivedCategory.Q.map
    (homComplexRestrictScalarsIso₂_naturality_left
      (ULift.ringEquiv : ULift.{max u v} R ≃+* R).symm
      (J := (liftComplexes.{u, v} R).obj I)
      ((liftComplexes.{u, v} R).map g))
  simp only [Functor.map_comp] at h₃
  let E := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (ULift.ringEquiv : ULift.{max u v} R ≃+* R)).mapHomologicalComplex (ComplexShape.up ℤ)
  have h₄ := congrArg DerivedCategory.Q.map
    (homComplexCongrIso₂_naturality_left (E.unitIso.app L).symm (E.unitIso.app L').symm
      (E.unitIso.app I).symm _ g (E.unitIso.inv.naturality g).symm)
  simp only [Functor.map_comp] at h₄
  exact ((CommSq.mk h₁.symm).horiz_comp (.horiz_comp ⟨h₂.symm⟩
    (.horiz_comp ⟨h₃.symm⟩ ⟨h₄.symm⟩))).w.symm

end Model

end Dualizing
