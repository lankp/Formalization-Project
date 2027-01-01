/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexComparison.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexComparisonNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the comparison and its naturality
in one file; docstrings; shorter proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso

/-!
# The derived internal Hom out of a strictly perfect complex

Let `(C, O)` be a ringed site and `E`, `F` complexes of `O`-modules. There is a natural morphism
`Q(SheafHom(E, F)) ⟶ RSheafHom(E, F)`. It is an isomorphism if `F` is K-injective, and also if `E`
is bounded with terms that are direct summands of finite free modules (Tag 08JH).

The derived internal Hom is a variable `D` of type
`AlgebraicGeometry.RingedSite.DerivedInternalHom`.

## Main definitions

* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison`: the comparison.

## Main results

* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_isIso`: for `E` strictly perfect the
  internal Hom of complexes is the derived one ([Stacks, Tag 08JH]).
* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_naturality`: the naturality.
* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_eq_homComparison_inv`: the case of a
  K-injective target.

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u d

namespace AlgebraicGeometry.RingedSite

/-- Two commutative squares and the inverse of a third one give a commutative square. -/
private lemma paste_inv_square {C : Type*} [Category C] {S S' P P' T T' U U' : C}
    (h : S ⟶ S') (c : S ⟶ P) (c' : S' ⟶ P') (cc : P ⟶ T) (cc' : P' ⟶ T')
    (m : U ⟶ T) (m' : U' ⟶ T') [IsIso m] [IsIso m']
    (hm : P ⟶ P') (uI : T ⟶ T') (u : U ⟶ U')
    (h1 : h ≫ c' = c ≫ hm) (h2 : hm ≫ cc' = cc ≫ uI) (h3 : m ≫ uI = u ≫ m') :
    h ≫ (c' ≫ cc' ≫ inv m') = (c ≫ cc ≫ inv m) ≫ u := by
  have key : uI ≫ inv m' = inv m ≫ u := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, h3, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, key]

variable (X : RingedSite.{u, u, u})
  [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]
  (D : DerivedInternalHom.{u, d} X)
  (E F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The comparison `Q(SheafHom(E, F)) ⟶ RSheafHom(E, F)`: the morphism to `SheafHom(E, I)` for the
K-injective resolution `F ⟶ I`, followed by the isomorphisms
`Q(SheafHom(E, I)) ≅ RSheafHom(E, I) ≅ RSheafHom(E, F)`. -/
def strictlyPerfectHomComparison :
    DerivedCategory.Q.obj (sheafHomComplex X E F).obj ⟶
      (D.hom.obj (op (DerivedCategory.Q.obj E))).obj (DerivedCategory.Q.obj F) :=
  DerivedCategory.Q.map (homMap X (𝟙 E) ((kInjectiveAugmentation X).app F)) ≫
    (D.homComparison E ((kInjectiveResolution X).obj F)).inv ≫
    inv ((D.hom.obj (op (DerivedCategory.Q.obj E))).map
      (DerivedCategory.Q.map ((kInjectiveAugmentation X).app F)))

/-- The comparison is an isomorphism if and only if `SheafHom(E, F) ⟶ SheafHom(E, I)` is a
quasi-isomorphism for the K-injective resolution `F ⟶ I`. -/
theorem strictlyPerfectHomComparison_isIso_iff :
    IsIso (strictlyPerfectHomComparison X D E F) ↔
      QuasiIso (homMap X (𝟙 E) ((kInjectiveAugmentation X).app F)) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  unfold strictlyPerfectHomComparison
  exact isIso_comp_right_iff _ _

/-- The comparison is an isomorphism if `F` is K-injective. -/
instance isIso_strictlyPerfectHomComparison_of_isKInjective [F.IsKInjective] :
    IsIso (strictlyPerfectHomComparison X D E F) :=
  (strictlyPerfectHomComparison_isIso_iff X D E F).2
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
      (isIso_Q_map_homMap_kInjectiveAugmentation X E F))

/-- **Tag 08JH.** Let `E` be a bounded complex whose terms are direct summands of finite free
modules. Then the comparison `Q(SheafHom(E, F)) ⟶ RSheafHom(E, F)` is an isomorphism. -/
@[stacks 08JH "representation by the finite direct-sum Hom complex"]
theorem strictlyPerfectHomComparison_isIso
    (hbdd : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hterm : ∀ i : ℤ, IsFiniteFreeSummand X (E.X i)) :
    IsIso (strictlyPerfectHomComparison X D E F) :=
  (strictlyPerfectHomComparison_isIso_iff X D E F).2
    (homMap_quasiIso_of_isFiniteFreeSummand X ((kInjectiveAugmentation X).app F) E hbdd hterm)

/-! ### Naturality -/

/-- The comparison `Q(SheafHom(E, F)) ⟶ RSheafHom(E, F)` is natural in `E` and in `F`. -/
theorem strictlyPerfectHomComparison_naturality
    (E E' F F' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (e : E' ⟶ E) (g : F ⟶ F') :
    DerivedCategory.Q.map (homMap X e g) ≫ strictlyPerfectHomComparison X D E' F' =
      strictlyPerfectHomComparison X D E F ≫
        ((D.hom.map (DerivedCategory.Q.map e).op).app (DerivedCategory.Q.obj F) ≫
          (D.hom.obj (op (DerivedCategory.Q.obj E'))).map (DerivedCategory.Q.map g)) := by
  let I := kInjectiveResolution X
  let ι := kInjectiveAugmentation X
  have hnat : g ≫ ι.app F' = ι.app F ≫ I.map g := ι.naturality g
  have h1 : DerivedCategory.Q.map (homMap X e g) ≫
        DerivedCategory.Q.map (homMap X (𝟙 E') (ι.app F')) =
      DerivedCategory.Q.map (homMap X (𝟙 E) (ι.app F)) ≫
        DerivedCategory.Q.map (homMap X e (I.map g)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, homMap_comp, homMap_comp, Category.id_comp,
      Category.comp_id, hnat]
  have h2 := (CommSq.vert_inv (g := D.homComparison E (I.obj F))
    (h := D.homComparison E' (I.obj F'))
    ⟨(Category.assoc _ _ _).trans (D.homComparison_natural e (I.map g))⟩).w
  refine paste_inv_square _ _ _ _ _ _ _ _ _ _ h1 h2 ?_
  rw [← Category.assoc, (D.hom.map (DerivedCategory.Q.map e).op).naturality
      (DerivedCategory.Q.map (ι.app F)), Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← hnat]
  exact congrArg _ rfl

/-- For a K-injective complex `I` the comparison is the inverse of the isomorphism
`RSheafHom(E, I) ≅ Q(SheafHom(E, I))` that belongs to the derived internal Hom. -/
theorem strictlyPerfectHomComparison_eq_homComparison_inv
    (E I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [I.IsKInjective] :
    strictlyPerfectHomComparison X D E I = (D.homComparison E I).inv := by
  have hKI : ((Functor.id
      (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)).obj
        I).IsKInjective := inferInstanceAs I.IsKInjective
  have hnat := D.homComparison_natural (𝟙 E) ((kInjectiveAugmentation X).app I)
  simp only [Functor.id_obj] at hnat
  refine (cancel_epi (D.homComparison E I).hom).mp ?_
  rw [Iso.hom_inv_id, strictlyPerfectHomComparison, ← Category.assoc, ← hnat]
  simp

end AlgebraicGeometry.RingedSite

end
