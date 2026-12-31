/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchangeStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeUnitSource
public import Preliminaries.CohomologyOnSites.InternalHom.TensorTotalDegreeFamily
import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction

/-!
# The interchange morphism for a strictly perfect source

Let `X` be a ringed site and let `A`, `I` be complexes of `O`-modules. The interchange morphism
`Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` is a quasi-isomorphism if `N` is strictly
perfect.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorTotalShortComplex`: the short complex `Tot(A ⊗ T)` for a short
  complex `T` of complexes.
* `AlgebraicGeometry.RingedSite.tensorTotalTermwiseSplitting`: a splitting of `T` in each degree
  gives one of `Tot(A ⊗ T)`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorHomInterchange_quasiIso_of_degreewiseSplit`: for a degreewise
  split short exact sequence of sources, the interchange morphism is a quasi-isomorphism for the
  middle one if it is one for the outer ones.
* `AlgebraicGeometry.RingedSite.tensorHomInterchange_quasiIso_of_isFiniteFreeSummand`: the
  interchange morphism is a quasi-isomorphism for a bounded `N` whose terms are direct summands of
  finite free modules.

## References

* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 0BYT](https://stacks.math.columbia.edu/tag/0BYT)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0ATN](https://stacks.math.columbia.edu/tag/0ATN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  curriedTensorAdditive curriedTensorObjAdditive hasFiniteBiproducts_sheafOfModules

variable (X : RingedSite.{u, u, u})

/-- The zero morphism of sheaves of modules sends every local section to zero. -/
private lemma zero_val_app_apply₅
    {P Q : SheafOfModules.{u} (ringSheaf X.O)}
    (W : X.Cᵒᵖ) (x : P.val.obj W) : ((0 : P ⟶ Q).val.app W) x = 0 := rfl

variable (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- `Tot(1 ⊗ 0) = 0`. -/
lemma tensorTotalMap_zero_right
    {B B' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} :
    tensorTotalMap X (𝟙 A) (0 : B ⟶ B') = 0 := by
  refine tensorTotal_hom_ext X fun U t r a b ↦ ?_
  refine Eq.trans (tensorTotalMap_tensorTotalSection X (𝟙 A) 0 U t r a b) ?_
  refine Eq.trans (congrArg (tensorTotalSection X A B' U t r
    ((HomologicalComplex.Hom.f (𝟙 A) t).val.app (op U) a)) (zero_val_app_apply₅ X (op U) b)) ?_
  exact (tensorTotalSection_zero_right X A B' U t r _).trans
    (zero_val_app_apply₅ X (op U) _).symm

/-- The short complex `Tot(A ⊗ T)` for a short complex `T` of complexes. -/
def tensorTotalShortComplex
    (T : ShortComplex
      (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)) :
    ShortComplex
      (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :=
  ShortComplex.mk (tensorTotalMap X (𝟙 A) T.f) (tensorTotalMap X (𝟙 A) T.g) (by
    rw [tensorTotalMap_comp, Category.comp_id, T.zero, tensorTotalMap_zero_right])

variable (T : ShortComplex
    (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ))
  (σ : ∀ q : ℤ, (T.map (HomologicalComplex.eval _ _ q)).Splitting)

/-- The family map of a family of identities is the identity. -/
private lemma tensorTotalDegreeFamilyMap_of_eq_id
    {B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (g : ∀ q, B.X q ⟶ B.X q) (hg : ∀ q, g q = 𝟙 (B.X q)) (n : ℤ) :
    tensorTotalDegreeFamilyMap X A g n = 𝟙 ((tensorTotal X A B).X n) :=
  (congrArg (fun g ↦ tensorTotalDegreeFamilyMap X A g n) (funext hg)).trans
    (tensorTotalDegreeFamilyMap_id X A n)

/-- A retraction of `T.f` in each degree gives one of `Tot(A ⊗ T.f)` in each degree. -/
lemma tensorTotalMap_f_comp_degreeFamilyMap (rr : ∀ q, T.X₂.X q ⟶ T.X₁.X q)
    (hr : ∀ q, T.f.f q ≫ rr q = 𝟙 (T.X₁.X q)) (n : ℤ) :
    (tensorTotalMap X (𝟙 A) T.f).f n ≫ tensorTotalDegreeFamilyMap X A rr n =
      𝟙 ((tensorTotal X A T.X₁).X n) := by
  rw [tensorTotalMap_comp_tensorTotalDegreeFamilyMap]
  exact tensorTotalDegreeFamilyMap_of_eq_id X A _ hr n

/-- A section of `T.g` in each degree gives one of `Tot(A ⊗ T.g)` in each degree. -/
lemma degreeFamilyMap_comp_tensorTotalMap_g (ss : ∀ q, T.X₃.X q ⟶ T.X₂.X q)
    (hs : ∀ q, ss q ≫ T.g.f q = 𝟙 (T.X₃.X q)) (n : ℤ) :
    tensorTotalDegreeFamilyMap X A ss n ≫ (tensorTotalMap X (𝟙 A) T.g).f n =
      𝟙 ((tensorTotal X A T.X₃).X n) := by
  rw [tensorTotalDegreeFamilyMap_comp_tensorTotalMap]
  exact tensorTotalDegreeFamilyMap_of_eq_id X A _ hs n

/-- For a retraction `r` of `T.f` and a section `s` of `T.g` with `r f + g s = 1` in each degree,
the same holds after `Tot(A ⊗ -)`. -/
lemma degreeFamilyMap_splitting_id (rr : ∀ q, T.X₂.X q ⟶ T.X₁.X q)
    (ss : ∀ q, T.X₃.X q ⟶ T.X₂.X q)
    (h : ∀ q, rr q ≫ T.f.f q + T.g.f q ≫ ss q = 𝟙 (T.X₂.X q)) (n : ℤ) :
    tensorTotalDegreeFamilyMap X A rr n ≫ (tensorTotalMap X (𝟙 A) T.f).f n +
        (tensorTotalMap X (𝟙 A) T.g).f n ≫ tensorTotalDegreeFamilyMap X A ss n =
      𝟙 ((tensorTotal X A T.X₂).X n) := by
  rw [tensorTotalDegreeFamilyMap_comp_tensorTotalMap,
    tensorTotalMap_comp_tensorTotalDegreeFamilyMap, ← tensorTotalDegreeFamilyMap_add]
  exact tensorTotalDegreeFamilyMap_of_eq_id X A _ h n

/-- A splitting of `T` in each degree gives a splitting of `Tot(A ⊗ T)` in each degree. -/
def tensorTotalTermwiseSplitting (n : ℤ) :
    ((tensorTotalShortComplex X A T).map (HomologicalComplex.eval _ _ n)).Splitting where
  r := tensorTotalDegreeFamilyMap X A (fun q ↦ show T.X₂.X q ⟶ T.X₁.X q from (σ q).r) n
  s := tensorTotalDegreeFamilyMap X A (fun q ↦ show T.X₃.X q ⟶ T.X₂.X q from (σ q).s) n
  f_r := tensorTotalMap_f_comp_degreeFamilyMap X A T _ (fun q ↦ (σ q).f_r) n
  s_g := degreeFamilyMap_comp_tensorTotalMap_g X A T _ (fun q ↦ (σ q).s_g) n
  id := degreeFamilyMap_splitting_id X A T _ _ (fun q ↦ (σ q).id) n

/-- If `T` splits in each degree, then `Tot(A ⊗ T)` is short exact. -/
lemma tensorTotalShortComplex_shortExact
    (T' : ShortComplex
      (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ))
    (σ' : ∀ q : ℤ, (T'.map (HomologicalComplex.eval _ _ q)).Splitting) :
    (tensorTotalShortComplex X A T').ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n ↦ (tensorTotalTermwiseSplitting X A T' σ' n).shortExact)

variable (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- Let the short complex `S` split in each degree. If the interchange morphism is a
quasi-isomorphism for `S.X₁` and `S.X₃`, then it is one for `S.X₂`. -/
theorem tensorHomInterchange_quasiIso_of_degreewiseSplit
    (S : ShortComplex
      (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ))
    (σs : ∀ q : ℤ, (S.map (HomologicalComplex.eval _ _ q)).Splitting)
    [QuasiIso (tensorHomInterchange X A I S.X₁)]
    [QuasiIso (tensorHomInterchange X A I S.X₃)] :
    QuasiIso (tensorHomInterchange X A I S.X₂) := by
  let φ : tensorTotalShortComplex X A (internalHomShortComplex X S I) ⟶
      internalHomShortComplex X S (tensorTotal X A I) :=
    { τ₁ := tensorHomInterchange X A I S.X₃
      τ₂ := tensorHomInterchange X A I S.X₂
      τ₃ := tensorHomInterchange X A I S.X₁
      comm₁₂ := by
        dsimp [tensorTotalShortComplex, internalHomShortComplex]
        rw [← tensorHomInterchange_natural X (𝟙 A) (𝟙 I) S.g, tensorTotalMap_id]
      comm₂₃ := by
        dsimp [tensorTotalShortComplex, internalHomShortComplex]
        rw [← tensorHomInterchange_natural X (𝟙 A) (𝟙 I) S.f, tensorTotalMap_id] }
  have h1 : QuasiIso φ.τ₁ := ‹QuasiIso (tensorHomInterchange X A I S.X₃)›
  have h3 : QuasiIso φ.τ₃ := ‹QuasiIso (tensorHomInterchange X A I S.X₁)›
  exact DCAG.TotalComplexQuasiIso.quasiIso_τ₂ φ
    (tensorTotalShortComplex_shortExact X A (internalHomShortComplex X S I)
      (internalHomTermwiseSplitting X S I σs))
    (HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun n ↦ (internalHomTermwiseSplitting X S (tensorTotal X A I) σs n).shortExact))

/-- Let `N` be bounded with terms that are direct summands of finite free modules. Then the
interchange morphism `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` is a quasi-isomorphism. -/
theorem tensorHomInterchange_quasiIso_of_isFiniteFreeSummand
    (N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hbdd : {i : ℤ | ¬ IsZero (N.X i)}.Finite)
    (hterm : ∀ i, IsFiniteFreeSummand X (N.X i)) :
    QuasiIso (tensorHomInterchange X A I N) := by
  let P : ObjectProperty (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) := fun N ↦
    QuasiIso (tensorHomInterchange X A I N)
  have : P.IsStableUnderRetracts :=
    ⟨fun ρ (_ : QuasiIso _) ↦ tensorHomInterchange_quasiIso_of_retract X A I ρ⟩
  exact prop_of_isFiniteFreeSummand X P (fun _ ↦ tensorHomInterchange_quasiIso_of_isZero X A I)
    (fun S σ (_ : QuasiIso _) (_ : QuasiIso _) ↦
      tensorHomInterchange_quasiIso_of_degreewiseSplit X A I S σ)
    (fun k ↦ tensorHomInterchange_quasiIso_of_unit X A I k (HomologicalComplex.singleObjXSelf _ k _)
      (HomologicalComplex.isZero_single_obj_X _ k _)) N hbdd hterm

end AlgebraicGeometry.RingedSite

end
