/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.DerivedPullbackUnitLaws
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.PseudoFunctor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekPullbackComparisonComp
public import TriangulatedCategories.Mates.AdjointTripleExtension

/-!
# The adjoint triple `(Lf^*, Rf_*, f^×)` on `D_qc` of schemes

On a category of quasi-compact quasi-separated schemes, the adjoint triples `Lf^* ⊣ Rf_* ⊣ f^×` of
functors on `D_qc` form an adjoint triple of pseudofunctors, in exactly one way with the canonical
isomorphisms of `L(-)^*`.  This is the instance of [GL26, Remark 7.23 (3)] for schemes.

The category of schemes is a full subcategory `P` of the category of all schemes whose objects are
quasi-compact and quasi-separated, for example that of the quasi-compact separated schemes.

## Main definitions

* `DCAG.Mates.schemeDqc`: `D_qc` with `L(-)^*` as a pseudofunctor on `P`.
* `DCAG.Mates.schemeDqcAdjointTriple`: the adjoint triple of pseudofunctors.

## Main results

* `DCAG.Mates.existsUnique_isAdjointTriple_schemeDqc`: existence and uniqueness of its unit
  and composition isomorphisms.

## Implementation notes

`D(𝒪_X)` is taken in the locally small model `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`,
in which AxiomMath states the right adjoint of `Rf_*`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Remark 7.23.
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry DCAG.Duality

namespace DCAG.Mates

open DCAG.CategoricalPreliminaries

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- The associativity of the composition isomorphisms of `L(-)^*` on `D_qc` (Stacks 0D5S). -/
private lemma pullbackCompIso_symm_assoc {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Y)
    (c : Y ⟶ Z) :
    (quasiCoherentDerivedPullbackCompIso (a ≫ b) c).symm.hom ≫
        whiskerLeft (quasiCoherentDerivedPullback' c)
          (quasiCoherentDerivedPullbackCompIso a b).symm.hom =
      eqToHom (by rw [Category.assoc]) ≫ (quasiCoherentDerivedPullbackCompIso a (b ≫ c)).symm.hom ≫
        whiskerRight (quasiCoherentDerivedPullbackCompIso b c).symm.hom
          (quasiCoherentDerivedPullback' a) ≫
          (Functor.associator (quasiCoherentDerivedPullback' c) (quasiCoherentDerivedPullback' b)
            (quasiCoherentDerivedPullback' a)).hom := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  have h : (quasiCoherentDerivedPullback' a).mapIso
        ((quasiCoherentDerivedPullbackCompIso b c).app K) ≪≫
          (quasiCoherentDerivedPullbackCompIso a (b ≫ c)).app K =
      (quasiCoherentDerivedPullbackCompIso a b).app _ ≪≫
        (quasiCoherentDerivedPullbackCompIso (a ≫ b) c).app K :=
    Iso.ext (quasiCoherentDerivedPullbackCompIso_assoc a b c K)
  refine (congrArg Iso.inv h).symm.trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm

/-- The left unit law of the composition isomorphisms of `L(-)^*` on `D_qc`. -/
private lemma pullbackCompIso_symm_id_comp {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (quasiCoherentDerivedPullbackCompIso (𝟙 X) f).symm.hom ≫
      whiskerLeft (quasiCoherentDerivedPullback' f)
        (quasiCoherentDerivedPullbackIdIso X (isQuasicoherent_homology_derivedPullback' _)).hom =
      eqToHom (by rw [Category.id_comp]) ≫
        (Functor.rightUnitor (quasiCoherentDerivedPullback' f)).inv := by
  refine NatTrans.ext (funext fun K ↦ ObjectProperty.hom_ext _ ?_)
  have h := congrArg (fun i ↦ i.inv.app K.obj ≫
    (derivedPullbackIdIso _).hom.app ((derivedPullback f).obj K.obj))
      (derivedPullbackCompIso_id_comp _ f)
  refine h.trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Iso.inv_hom_id_app _ _)

/-- The right unit law of the composition isomorphisms of `L(-)^*` on `D_qc`. -/
private lemma pullbackCompIso_symm_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (quasiCoherentDerivedPullbackCompIso f (𝟙 Y)).symm.hom ≫ whiskerRight
        (quasiCoherentDerivedPullbackIdIso Y (isQuasicoherent_homology_derivedPullback' _)).hom
          (quasiCoherentDerivedPullback' f) =
      eqToHom (by rw [Category.comp_id]) ≫
        (Functor.leftUnitor (quasiCoherentDerivedPullback' f)).inv := by
  refine NatTrans.ext (funext fun K ↦ ObjectProperty.hom_ext _ ?_)
  have h := congrArg (fun i ↦ i.inv.app K.obj ≫
    (derivedPullback f).map ((derivedPullbackIdIso _).hom.app K.obj))
      (derivedPullbackCompIso_comp_id f)
  refine h.trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (congrArg (· ≫ _) (Category.id_comp _)).trans
    ((derivedPullback f).mapIso ((derivedPullbackIdIso _).app K.obj)).inv_hom_id

variable (P : ObjectProperty Scheme.{u}) [∀ X : P.FullSubcategory, CompactSpace X.obj]
  [∀ X : P.FullSubcategory, QuasiSeparatedSpace X.obj]

/-- **The pullback pseudofunctor on `D_qc` of schemes**: `D_qc(X)`, `Lf^*`, `Rf_*`, `Lf^* ⊣ Rf_*`,
and the canonical unit and composition isomorphisms of `L(-)^*` ([Stacks, Tag 0D5S]), on the full
subcategory `P` of quasi-compact quasi-separated schemes.  It is `instance_reducible`, because it
carries the category structure of `D_qc(X)`. -/
@[instance_reducible, simps! obj pull push]
def schemeDqc : PullPseudofunctor P.FullSubcategory where
  obj X := quasiCoherentDerivedCategory X.obj
  pull f := quasiCoherentDerivedPullback' f.hom
  push f := quasiCoherentDerivedPushforward f.hom
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f.hom)
  adj f := quasiCoherentDerivedAdjunction f.hom (isQuasicoherent_homology_derivedPullback' f.hom)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f.hom)
  pullId X := quasiCoherentDerivedPullbackIdIso X.obj (isQuasicoherent_homology_derivedPullback' _)
  pullComp f g := (quasiCoherentDerivedPullbackCompIso f.hom g.hom).symm
  pull_assoc a b c := by exact pullbackCompIso_symm_assoc a.hom b.hom c.hom
  pull_id_comp f := by exact pullbackCompIso_symm_id_comp f.hom
  pull_comp_id f := by exact pullbackCompIso_symm_comp_id f.hom

/-- **The adjoint triple of pseudofunctors** `(Lf^*, Rf_*, f^×)` on `D_qc` of quasi-compact
quasi-separated schemes: the adjoint pair `schemeDqc` with the right adjoints `f^×` of `Rf_*`
(Stacks 0A9E), whose unit and composition isomorphisms are the conjugates of those of `R(-)_*`. -/
def schemeDqcAdjointTriple : AdjointTriple P.FullSubcategory :=
  .ofPull (schemeDqc P)
    (fun f ↦ twistedInverseImage f.hom (isQuasicoherent_homology_derivedPushforward_of_qcqs f.hom))
    (fun f ↦ twistedInverseImageAdjunction f.hom
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f.hom))

/-- **Remark 7.23 (3)** (`rem:abstract_nonsense_for_base_change3`), the instance of schemes: let `P`
be a full subcategory of the category of schemes whose objects are quasi-compact and
quasi-separated.  For `D_qc` of the schemes in `P`, the pseudofunctor `L(-)^*` with the adjoint
triples `Lf^* ⊣ Rf_* ⊣ f^×` extends in exactly one way to an adjoint triple of pseudofunctors.

Source statement: Suppose we have a contravariant $^{\ast}$ or a covariant $_{\ast}$ pseudofunctor
on $\mathbf{S}$. Suppose furthermore that for each morphism $f\colon X\to Y$ on $\mathbf{S}$, there
is an adjoint triple $f^\ast\dashv f_\ast\dashv f^\times$, that we fix for each $f$. Then the data
of these adjoint triples extend uniquely to an adjoint triple of pseudofunctors $(^{\ast},\,
_{\ast},\, ^{\times})$. [...] Two instances where this result applies to are $D_{\operatorname{qc}}$
for quasi-compact separated schemes [Lipman, (3.10), first paragraph] [...].

The printed case is the one where `P` consists of the quasi-compact separated schemes.  The unit and
composition isomorphisms of `L(-)^*` are `L(𝟙)^* ≅ 𝟭` and `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`
([Stacks, Tag 0D5S]). -/
@[paper GL26 "rem:abstract_nonsense_for_base_change3" "D_qc of schemes"]
theorem existsUnique_isAdjointTriple_schemeDqc :
    ∃! d : (∀ X : P.FullSubcategory, quasiCoherentDerivedPushforward (𝟙 X : X ⟶ X).hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            𝟭 (quasiCoherentDerivedCategory X.obj)) ×
        (∀ {X Y Z : P.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
          quasiCoherentDerivedPushforward (f ≫ g).hom
              (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            quasiCoherentDerivedPushforward f.hom
                (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
              quasiCoherentDerivedPushforward g.hom
                (isQuasicoherent_homology_derivedPushforward_of_qcqs _)) ×
        (∀ X : P.FullSubcategory, twistedInverseImage (𝟙 X : X ⟶ X).hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            𝟭 (quasiCoherentDerivedCategory X.obj)) ×
        (∀ {X Y Z : P.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
          twistedInverseImage (f ≫ g).hom
              (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            twistedInverseImage g.hom (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
              twistedInverseImage f.hom (isQuasicoherent_homology_derivedPushforward_of_qcqs _)),
      IsAdjointTriple (fun X : P.FullSubcategory ↦ quasiCoherentDerivedCategory X.obj)
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedPullback' f.hom)
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedPushforward f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ twistedInverseImage f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedAdjunction f.hom
          (isQuasicoherent_homology_derivedPullback' _)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ twistedInverseImageAdjunction f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun X ↦ quasiCoherentDerivedPullbackIdIso X.obj
          (isQuasicoherent_homology_derivedPullback' _))
        (fun {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) ↦
          (quasiCoherentDerivedPullbackCompIso f.hom g.hom).symm)
        d.1 d.2.1 d.2.2.1 d.2.2.2 :=
  AdjointTriple.existsUnique_isAdjointTriple_of_pull (schemeDqc P)
    (fun f ↦ twistedInverseImage f.hom (isQuasicoherent_homology_derivedPushforward_of_qcqs f.hom))
    (fun f ↦ twistedInverseImageAdjunction f.hom
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f.hom))

end DCAG.Mates
