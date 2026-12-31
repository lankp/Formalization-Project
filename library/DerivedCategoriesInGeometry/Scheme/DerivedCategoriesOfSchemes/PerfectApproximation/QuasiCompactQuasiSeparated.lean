/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/QuasiCompactQuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.AffineScheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Glueing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.LocallySmall
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle

/-!
# Approximation by perfect complexes on quasi-compact and quasi-separated schemes

## Main results

* `AlgebraicGeometry.PerfectApproximation.hasApproximationByPerfectComplexes_of_sup_affine`: let
  `X = U ∪ V` with `U` quasi-compact, `V` affine and `U ∩ V` quasi-compact. If approximation by
  perfect complexes holds on `U`, then it holds on `X`.
* `AlgebraicGeometry.PerfectApproximation.hasApproximationByPerfectComplexes`: approximation by
  perfect complexes holds on every quasi-compact and quasi-separated scheme.

## References

* [Stacks, Tag 08ER](https://stacks.math.columbia.edu/tag/08ER)
* [Stacks, Tag 08ES](https://stacks.math.columbia.edu/tag/08ES)
-/

-- The locally small models of the derived categories.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace

universe w u

namespace AlgebraicGeometry

/-- If the cohomology of the outer objects of a distinguished triangle is supported on `T`, then so
is that of the middle one. -/
theorem isZero_stalk_homology_obj₂_of_distinguished {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasDerivedCategory.{w} (_root_.SheafOfModules.{u} O)] (T : Set X)
    (S : Triangle (DerivedCategory (_root_.SheafOfModules.{u} O)))
    (hS : S ∈ distTriang (DerivedCategory (_root_.SheafOfModules.{u} O)))
    (h₁ : ∀ (i : ℤ) (x : X), x ∉ T →
      IsZero (TopCat.Presheaf.stalk (X := X)
        (((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).obj
          S.obj₁).val.presheaf) x))
    (h₃ : ∀ (i : ℤ) (x : X), x ∉ T →
      IsZero (TopCat.Presheaf.stalk (X := X)
        (((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).obj
          S.obj₃).val.presheaf) x))
    (i : ℤ) (x : X) (hx : x ∉ T) :
    IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).obj
        S.obj₂).val.presheaf) x) := by
  rw [← SheafOfModules.isZero_stalkFunctor_obj_iff O x]
  exact ((DerivedCategory.HomologySequence.exact₂ S hS i).map
    (SheafOfModules.stalkFunctor O x)).isZero_of_both_isZero
      ((SheafOfModules.isZero_stalkFunctor_obj_iff O x _).2 (h₁ i x hx))
      ((SheafOfModules.isZero_stalkFunctor_obj_iff O x _).2 (h₃ i x hx))

end AlgebraicGeometry

namespace AlgebraicGeometry.PerfectApproximation

open DCAG.Duality.OpenImmersion

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-! ### Restriction to opens -/

/-- Isomorphic objects of `D(𝒪_Y)` have isomorphic stalks of cohomology sheaves. -/
def stalkHomologyMapIso {Y : Scheme.{u}} {K L : DerivedCategory Y.Modules} (e : K ≅ L) (i : ℤ)
    (x : Y) :
    TopCat.Presheaf.stalk (X := Y)
        (((DerivedCategory.homologyFunctor Y.Modules i).obj K).val.presheaf) x ≅
      TopCat.Presheaf.stalk (X := Y)
        (((DerivedCategory.homologyFunctor Y.Modules i).obj L).val.presheaf) x :=
  (Scheme.Modules.toPresheaf Y ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
    ((DerivedCategory.homologyFunctor Y.Modules i).mapIso e)

/-- If `Hⁱ(F|_O)` is zero, then the stalks of `Hⁱ(F)` at the points of `O` are zero. -/
theorem isZero_stalk_homology_of_isZero_homology_derivedRestrict {X : Scheme.{u}}
    (O : X.Opens) (F : DerivedCategory X.Modules) (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor O.toScheme.Modules i).obj
      ((derivedRestrict O.ι).obj F))) {x : X} (hx : x ∈ O) :
    IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules i).obj F).val.presheaf) x) :=
  ((isZero_homology_iff_forall_isZero_stalk _ i).1 h ⟨x, hx⟩).of_iso
    (stalkHomologyDerivedRestrictIso O.ι F i ⟨x, hx⟩).symm

/-- The restriction of an `m`-pseudo-coherent object to an open is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_derivedRestrict {X : Scheme.{u}} (O : X.Opens)
    (E : DerivedCategory X.Modules) (m : ℤ)
    (hE : RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E m) :
    RingedSpace.IsPseudoCoherentFrom (X := O.toScheme.toRingedSpace)
      ((derivedRestrict O.ι).obj E) m := by
  let K := (DerivedCategory.Q (C := X.Modules)).objPreimage E
  let eK : (DerivedCategory.Q (C := X.Modules)).obj K ≅ E :=
    (DerivedCategory.Q (C := X.Modules)).objObjPreimageIso E
  have hK : RingedSpace.IsPseudoCoherentComplexFrom (X := X.toRingedSpace) K m :=
    RingedSpace.isPseudoCoherentComplexFrom_of_iso E m hE K eK
  have h₁ : RingedSpace.IsPseudoCoherentFrom (X := O.toScheme.toRingedSpace)
      ((DerivedCategory.Q (C := O.toScheme.Modules)).obj (RingedSpace.restrictComplex K O)) m :=
    ⟨_, RingedSpace.isPseudoCoherentComplexFrom_restrictComplex K m hK O,
      ⟨Iso.refl ((DerivedCategory.Q (C := O.toScheme.Modules)).obj
        (RingedSpace.restrictComplex K O))⟩⟩
  let e : (DerivedCategory.Q (C := O.toScheme.Modules)).obj (RingedSpace.restrictComplex K O) ≅
      (derivedRestrict O.ι).obj E :=
    (DerivedCategory.Q (C := O.toScheme.Modules)).mapIso
        (DCAG.Duality.CompactPerfect.restrictModulesComplexIso O K) ≪≫
      (DCAG.Duality.CompactPerfect.derivedRestrictQIso O.ι K).symm ≪≫
        (derivedRestrict O.ι).mapIso eK
  exact @RingedSpace.IsPseudoCoherentFrom.of_iso O.toScheme.toRingedSpace
    (Scheme.Modules.hasDerivedCategory O.toScheme) _ _ m h₁ e

/-- Let `Y` be covered by two opens. If the restrictions of `γ : g ⟶ E` to both approximate from the
degree `m`, then so does `γ`. -/
theorem approximatesFrom_of_derivedRestrict_two {Y A B : Scheme.{u}} (jA : A ⟶ Y) (jB : B ⟶ Y)
    [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hcov : ∀ y : Y, (∃ x, jA x = y) ∨ (∃ x, jB x = y)) {g E : DerivedCategory Y.Modules}
    (γ : g ⟶ E) (m : ℤ)
    (hA : DerivedCategory.ApproximatesFrom ((derivedRestrict jA).map γ) m)
    (hB : DerivedCategory.ApproximatesFrom ((derivedRestrict jB).map γ) m) :
    DerivedCategory.ApproximatesFrom γ m := by
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle γ
  refine (DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃ _ hT m).2 fun i hi ↦ ?_
  refine isZero_homology_of_isZero_homology_derivedRestrict_two jA jB hcov C i ?_ ?_
  · exact (DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃ _
      ((derivedRestrict jA).map_distinguished _ hT) m).1 hA i hi
  · exact (DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃ _
      ((derivedRestrict jB).map_distinguished _ hT) m).1 hB i hi

/-! ### The step from `U` to `U ∪ V` -/

/-- Approximation for `(T, E, m)`, in the locally small model. -/
private abbrev Approx (X : Scheme.{u}) (T : Set X) (E : DerivedCategory X.Modules) (m : ℤ) :
    Prop :=
  ∃ P : DerivedCategory X.Modules,
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) P ∧
      (∀ (i : ℤ) (x : X), x ∉ T → IsZero (TopCat.Presheaf.stalk (X := X)
        (((DerivedCategory.homologyFunctor X.Modules i).obj P).val.presheaf) x)) ∧
      ∃ α : P ⟶ E, DerivedCategory.ApproximatesFrom α m

/-- On a cover by two opens, an approximation `α : P ⟶ F|_A` from a perfect `P` vanishing on the
overlap extends to a perfect `g` vanishing on `B` and an approximation `g ⟶ F`, if `F|_B` has
vanishing cohomology from degree `m` on. -/
private theorem exists_isPerfect_extension_approximatesFrom {Y A B C : Scheme.{u}}
    (jA : A ⟶ Y) (jB : B ⟶ Y) (iA : C ⟶ A) (iB : C ⟶ B) [IsOpenImmersion jA]
    [IsOpenImmersion jB] [IsOpenImmersion iA] [IsOpenImmersion iB] (hsq : IsPullback iA iB jA jB)
    (hcov : ∀ y : Y, (∃ x, jA x = y) ∨ (∃ x, jB x = y)) (P : DerivedCategory A.Modules)
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := A.toRingedSpace) P)
    (hp : IsZero ((derivedRestrict iA).obj P)) (F : DerivedCategory Y.Modules) (m : ℤ)
    (α : P ⟶ (derivedRestrict jA).obj F) (hα : DerivedCategory.ApproximatesFrom α m)
    (hFB : ∀ i : ℤ, m ≤ i → IsZero ((DerivedCategory.homologyFunctor B.Modules i).obj
      ((derivedRestrict jB).obj F))) :
    ∃ (g : DerivedCategory Y.Modules) (_ : (derivedRestrict jA).obj g ≅ P) (γ : g ⟶ F),
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) g ∧
        IsZero ((derivedRestrict jB).obj g) ∧ DerivedCategory.ApproximatesFrom γ m := by
  obtain ⟨g, eg, γ, hgB, hγ⟩ :=
    exists_extension_of_isZero_derivedRestrict jA jB iA iB hsq hcov P hp F α
  refine ⟨g, eg, γ, isPerfect_of_isPerfect_derivedRestrict_two jA jB hcov g
      (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso eg.symm hP)
      (AlgebraicGeometry.RingedSpace.isPerfect_of_isZero hgB), hgB, ?_⟩
  refine approximatesFrom_of_derivedRestrict_two jA jB hcov γ m ?_ ?_
  · rw [hγ]
    exact (DerivedCategory.approximatesFrom_iso_comp_iff eg α m).2 hα
  · exact DerivedCategory.approximatesFrom_of_isZero _ m
      (fun i _ ↦ (DerivedCategory.homologyFunctor _ i).map_isZero hgB) hFB

/-- Let `X = W ∪ V` with `X ∖ T ⊆ W`, and let the cohomology of `F` vanish on `W` from the degree
`m` on. If `P` is a perfect object on `V` that vanishes on `V ∩ W` and `P ⟶ F|_V` approximates from
the degree `m`, then approximation holds for `(T, F, m)`. -/
private theorem approx_of_approx_restrict {X : Scheme.{u}} (W V : X.Opens) (hWV : W ⊔ V = ⊤)
    (T : Set X) (hTW : ∀ x : X, x ∉ T → x ∈ W) (F : DerivedCategory X.Modules) (m : ℤ)
    (hFW : ∀ i : ℤ, m ≤ i → IsZero ((DerivedCategory.homologyFunctor W.toScheme.Modules i).obj
      ((derivedRestrict W.ι).obj F)))
    (P : DerivedCategory V.toScheme.Modules)
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := V.toScheme.toRingedSpace) P)
    (hPW : ∀ (i : ℤ) (x : V.toScheme), x.1 ∈ W → IsZero (TopCat.Presheaf.stalk
      (((DerivedCategory.homologyFunctor V.toScheme.Modules i).obj P).val.presheaf) x))
    (α : P ⟶ (derivedRestrict V.ι).obj F) (hα : DerivedCategory.ApproximatesFrom α m) :
    Approx X T F m := by
  let iA := X.homOfLE (inf_le_left : V ⊓ W ≤ V)
  let iB := X.homOfLE (inf_le_right : V ⊓ W ≤ W)
  have hsq : IsPullback iA iB V.ι W.ι := isPullback_opens_inf V W
  have hcov : ∀ y : X, (∃ x, V.ι x = y) ∨ (∃ x, W.ι x = y) :=
    exists_ι_eq_or_of_sup_eq_top (by rwa [sup_comm])
  have hp : IsZero ((derivedRestrict iA).obj P) :=
    isZero_derivedRestrict_of_isZero_stalk iA P fun i x ↦
      hPW i (iA x) ((X.homOfLE_apply _ x : (iA x).1 = x.1) ▸ x.2.2)
  obtain ⟨g, -, γ, hg, hgW, hγ⟩ := exists_isPerfect_extension_approximatesFrom V.ι W.ι iA iB hsq
    hcov P hP hp F m α hα hFW
  exact ⟨g, hg, fun i x hx ↦ isZero_stalk_of_isZero_derivedRestrict W.ι g hgW i ⟨x, hTW x hx⟩,
    γ, hγ⟩

/-- Let `O ≤ W` be opens of `X`. If the stalks of `Hⁱ(F)` at the points of `O` are zero, then so is
`Hⁱ((F|_W)|_O)`. -/
private theorem isZero_homology_restrict_homOfLE {X : Scheme.{u}} {O W : X.Opens} (h : O ≤ W)
    (F : DerivedCategory X.Modules) (i : ℤ)
    (hF : ∀ x : X, x ∈ O → IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules i).obj F).val.presheaf) x)) :
    IsZero ((DerivedCategory.homologyFunctor O.toScheme.Modules i).obj
      ((derivedRestrict (X.homOfLE h)).obj ((derivedRestrict W.ι).obj F))) := by
  refine (isZero_homology_iff_forall_isZero_stalk _ i).2 fun y ↦ ?_
  refine IsZero.of_iso (hF _ ?_) (stalkHomologyDerivedRestrictIso (X.homOfLE h) _ i y ≪≫
    stalkHomologyDerivedRestrictIso W.ι F i (X.homOfLE h y))
  have e : W.ι (X.homOfLE h y) = y.1 := X.homOfLE_apply h y
  exact e ▸ y.2

/-- Extension of an approximation from `U` to `U ∪ V'` by zero on `V'`, for `V'` disjoint from
`T`, when the cohomology of the object vanishes off `T` from degree `t` on. -/
private theorem exists_extension_approximatesFrom {X : Scheme.{u}} (U Vt : X.Opens) (T : Set X)
    (hVt : ∀ x : X, x ∈ Vt → x ∉ T) (F : DerivedCategory X.Modules) (t : ℤ)
    (hF : ∀ (i : ℤ) (x : X), t ≤ i → x ∉ T → IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules i).obj F).val.presheaf) x))
    (P : DerivedCategory U.toScheme.Modules)
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := U.toScheme.toRingedSpace) P)
    (hPT : ∀ (i : ℤ) (x : U.toScheme), x.1 ∉ T → IsZero (TopCat.Presheaf.stalk
      (((DerivedCategory.homologyFunctor U.toScheme.Modules i).obj P).val.presheaf) x))
    (a : P ⟶ (derivedRestrict U.ι).obj F) (ha : DerivedCategory.ApproximatesFrom a t) :
    ∃ (A : DerivedCategory (U ⊔ Vt).toScheme.Modules)
      (γ : A ⟶ (derivedRestrict (U ⊔ Vt).ι).obj F),
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (U ⊔ Vt).toScheme.toRingedSpace) A ∧
        (∀ (i : ℤ) (x : (U ⊔ Vt).toScheme), x.1 ∉ T → IsZero (TopCat.Presheaf.stalk
          (((DerivedCategory.homologyFunctor (U ⊔ Vt).toScheme.Modules i).obj A).val.presheaf)
            x)) ∧
        DerivedCategory.ApproximatesFrom γ t := by
  let W := U ⊔ Vt
  let jA := X.homOfLE (le_sup_left : U ≤ W)
  let jB := X.homOfLE (le_sup_right : Vt ≤ W)
  let iA := X.homOfLE (inf_le_left : U ⊓ Vt ≤ U)
  let iB := X.homOfLE (inf_le_right : U ⊓ Vt ≤ Vt)
  have hsq : IsPullback iA iB jA jB := isPullback_opens_inf_le le_sup_left le_sup_right
  have hcov : ∀ y : W.toScheme, (∃ x, jA x = y) ∨ (∃ x, jB x = y) := by
    intro y
    rcases y.2 with h | h
    · exact Or.inl ⟨⟨y.1, h⟩, Subtype.ext (X.homOfLE_apply _ _)⟩
    · exact Or.inr ⟨⟨y.1, h⟩, Subtype.ext (X.homOfLE_apply _ _)⟩
  let θ : derivedRestrict U.ι ≅ derivedRestrict W.ι ⋙ derivedRestrict jA :=
    derivedRestrictCongr (X.homOfLE_ι (le_sup_left : U ≤ W)).symm ≪≫
      derivedRestrictCompIso jA W.ι
  let FW := (derivedRestrict W.ι).obj F
  have hp : IsZero ((derivedRestrict iA).obj P) :=
    isZero_derivedRestrict_of_isZero_stalk iA P fun i x ↦
      hPT i (iA x) ((X.homOfLE_apply _ x : (iA x).1 = x.1) ▸ hVt _ x.2.2)
  obtain ⟨A, eA, γ, hA, hAB, hγ⟩ := exists_isPerfect_extension_approximatesFrom jA jB iA iB hsq
    hcov P hP hp FW t (a ≫ θ.hom.app F)
    ((DerivedCategory.approximatesFrom_comp_iso_iff a (θ.app F) t).2 ha)
    (fun i hi ↦ isZero_homology_restrict_homOfLE le_sup_right F i
      fun x hx ↦ hF i x hi (hVt x hx))
  refine ⟨A, γ, hA, fun i x hx ↦ ?_, hγ⟩
  rcases hcov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact (hPT i y ((X.homOfLE_apply _ y : (jA y).1 = y.1) ▸ hx)).of_iso
      ((stalkHomologyDerivedRestrictIso jA A i y).symm ≪≫ stalkHomologyMapIso eA i y)
  · exact isZero_stalk_of_isZero_derivedRestrict jB A hAB i y

/-- Given an approximation `γ : A ⟶ F|_W` from the top degree `t` of `F|_W`, there is a perfect
object `R` supported on `T` with a morphism `R ⟶ F` whose cone has vanishing cohomology on `W`
from degree `t` on. -/
private theorem exists_isPerfect_cone {X : Scheme.{u}} (W V : X.Opens) (hWV : W ⊔ V = ⊤)
    (hV : IsAffineOpen V) (hWVc : IsCompact ((W : Set X) ∩ V)) (T : Set X)
    (hTW : ∀ x : X, x ∉ T → x ∈ W) (F : DerivedCategory X.Modules)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj F).IsQuasicoherent)
    (t : ℤ) (hFW : ∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor
      W.toScheme.Modules i).obj ((derivedRestrict W.ι).obj F)))
    (A : DerivedCategory W.toScheme.Modules)
    (hA : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := W.toScheme.toRingedSpace) A)
    (hAT : ∀ (i : ℤ) (x : W.toScheme), x.1 ∉ T → IsZero (TopCat.Presheaf.stalk
      (((DerivedCategory.homologyFunctor W.toScheme.Modules i).obj A).val.presheaf) x))
    (γ : A ⟶ (derivedRestrict W.ι).obj F) (hγ : DerivedCategory.ApproximatesFrom γ t) :
    ∃ (R : DerivedCategory X.Modules) (φ : R ⟶ F),
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) R ∧
        (∀ (i : ℤ) (x : X), x ∉ T → IsZero (TopCat.Presheaf.stalk (X := X)
          (((DerivedCategory.homologyFunctor X.Modules i).obj R).val.presheaf) x)) ∧
        ∀ (F' : DerivedCategory X.Modules) (v : F ⟶ F') (w : F' ⟶ R⟦(1 : ℤ)⟧),
          Triangle.mk φ v w ∈ distTriang (DerivedCategory X.Modules) → ∀ i : ℤ, t ≤ i →
            IsZero ((DerivedCategory.homologyFunctor W.toScheme.Modules i).obj
              ((derivedRestrict W.ι).obj F')) := by
  obtain ⟨R, f, φ, hR, hφ⟩ := exists_isPerfect_glueing W V hWV hV hWVc F hqc A hA γ
  refine ⟨R, φ, hR, fun i x hx ↦ ?_, fun F' v w hT i hi ↦ ?_⟩
  · have hxW := hTW x hx
    refine IsZero.of_iso ?_ ((stalkHomologyDerivedRestrictIso W.ι R i ⟨x, hxW⟩).symm ≪≫
      stalkHomologyMapIso f i ⟨x, hxW⟩)
    exact isZero_stalk_homology_biprod_shift W.toScheme.ringCatSheaf A A ⟨x, hxW⟩
      (fun j ↦ hAT j _ hx) (fun j ↦ hAT j _ hx) i
  · have hA' : ∀ j : ℤ, t < j →
        IsZero ((DerivedCategory.homologyFunctor W.toScheme.Modules j).obj A) := fun j hj ↦
      have := hγ.1 j hj
      (hFW j hj).of_iso (asIso ((DerivedCategory.homologyFunctor _ j).map γ))
    have hepi : Epi ((DerivedCategory.homologyFunctor W.toScheme.Modules t).map
        ((derivedRestrict W.ι).map φ)) := by
      rw [hφ, Functor.map_comp, Functor.map_comp]
      have := hγ.2
      infer_instance
    refine DerivedCategory.HomologySequence.isZero_homology_obj₃_of_epi_top _
      ((derivedRestrict W.ι).map_distinguished _ hT) t (fun j hj ↦ ?_) hFW hepi i hi
    refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ j).mapIso f)
    refine IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨hA' j hj, ?_⟩)
      ((DerivedCategory.homologyFunctor _ j).mapBiprod _ _)
    exact (DerivedCategory.isZero_homology_shift_iff A j).2 (hA' (j + 1) (by lia))

/-- The objects of `D(𝒪_X)` with quasi-coherent cohomology that are `c`-pseudo-coherent and whose
cohomology is supported on `T` in the degrees `≥ c`. -/
private def SupportedFrom (X : Scheme.{u}) (T : Set X) (c : ℤ) (F : DerivedCategory X.Modules) :
    Prop :=
  (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj F).IsQuasicoherent) ∧
    RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) F c ∧
      ∀ (i : ℤ) (x : X), c ≤ i → x ∉ T →
        IsZero (TopCat.Presheaf.stalk (X := X)
          (((DerivedCategory.homologyFunctor X.Modules i).obj F).val.presheaf) x)

/-- For a closed subset `T` of `X = U ∪ V`, the open `U ∪ (V ∖ T)`. -/
private def supDiff {X : Scheme.{u}} (U V : X.Opens) {T : Set X} (hT : IsClosed T) : X.Opens :=
  U ⊔ (V ⊓ ⟨Tᶜ, hT.isOpen_compl⟩)

section Topology

variable {X : Scheme.{u}} {U V : X.Opens} {T : Set X} (hT : IsClosed T)

/-- The points outside `T` lie in `U ∪ (V ∖ T)`. -/
private theorem mem_supDiff_of_notMem (hUV : U ⊔ V = ⊤) {x : X} (hx : x ∉ T) :
    x ∈ supDiff U V hT := by
  rcases (hUV ▸ trivial : x ∈ U ⊔ V) with h | h
  exacts [Or.inl h, Or.inr ⟨h, hx⟩]

/-- The opens `U ∪ (V ∖ T)` and `V` cover `X`. -/
private theorem supDiff_sup_eq_top (hUV : U ⊔ V = ⊤) : supDiff U V hT ⊔ V = ⊤ := by
  rw [eq_top_iff, ← hUV]
  exact sup_le_sup_right le_sup_left V

/-- The open `U ∪ (V ∖ T)` is quasi-compact. -/
private theorem isCompact_supDiff (hU : IsCompact (U : Set X)) (hV : IsAffineOpen V)
    (hTc : IsRetrocompact Tᶜ) : IsCompact (supDiff U V hT : Set X) :=
  hU.union (by simpa only [Set.inter_comm] using hTc hV.isCompact V.isOpen :
    IsCompact ((V : Set X) ∩ Tᶜ))

/-- The intersection of `U ∪ (V ∖ T)` with `V` is quasi-compact. -/
private theorem isCompact_supDiff_inter (hV : IsAffineOpen V)
    (hUVc : IsCompact ((U : Set X) ∩ V)) (hTc : IsRetrocompact Tᶜ) :
    IsCompact ((supDiff U V hT : Set X) ∩ V) := by
  have : (supDiff U V hT : Set X) ∩ V = ((U : Set X) ∩ V) ∪ (Tᶜ ∩ (V : Set X)) := by
    ext x
    simp only [supDiff, TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_inf,
      TopologicalSpace.Opens.coe_mk, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
      SetLike.mem_coe]
    tauto
  exact this ▸ hUVc.union (hTc hV.isCompact V.isOpen)

omit hT in
/-- The complement of `T ∖ U` in `V` is retrocompact. -/
private theorem isRetrocompact_compl_preimage_inter_compl (hV : IsAffineOpen V)
    (hUVc : IsCompact ((U : Set X) ∩ V)) (hTc : IsRetrocompact Tᶜ) :
    IsRetrocompact ((V.ι.base ⁻¹' (T ∩ (U : Set X)ᶜ))ᶜ : Set V.toScheme) := by
  have : IsAffine V.toScheme := hV
  have hc : (V.ι.base ⁻¹' (T ∩ (U : Set X)ᶜ))ᶜ =
      V.ι.base ⁻¹' Tᶜ ∪ ((V.ι ⁻¹ᵁ U : V.toScheme.Opens) : Set V.toScheme) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_inter_iff, not_and_or,
      not_not, Set.mem_union, TopologicalSpace.Opens.map_coe, SetLike.mem_coe]
  rw [hc]
  refine (hTc.preimage_of_isOpenEmbedding V.ι.isOpenEmbedding).union ?_
  refine IsCompact.isRetrocompact ?_ (V.ι ⁻¹ᵁ U).isOpen
  rw [V.ι.isOpenEmbedding.isEmbedding.isCompact_iff, ← Scheme.Hom.coe_image,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  simpa [Set.inter_comm] using hUVc

end Topology

/-- Suppose that approximation in the degree `m` holds on `V` for `T ∖ U` and all objects with the
property `SupportedFrom` from the degree `m - r_V`. Let `F` have the property `SupportedFrom X T c`
with `c ≤ m - r_V`. If the cohomology of `F` vanishes on `W = U ∪ (V ∖ T)` from a degree `t` with
`t ≤ m` and `t ≤ m - r_V` on, then approximation holds for `(T, F, m)`. -/
private theorem approx_of_isZero_homology_restrict {X : Scheme.{u}} {U V : X.Opens} {T : Set X}
    (hT : IsClosed T) (hUV : U ⊔ V = ⊤) {rV c m : ℤ}
    (hrV : ∀ E, SupportedFrom V.toScheme (V.ι.base ⁻¹' (T ∩ (U : Set X)ᶜ)) (m - rV) E →
      Approx V.toScheme (V.ι.base ⁻¹' (T ∩ (U : Set X)ᶜ)) E m) (hc : c ≤ m - rV)
    {F : DerivedCategory X.Modules} (hF : SupportedFrom X T c F) {t : ℤ} (htm : t ≤ m)
    (htr : t ≤ m - rV)
    (hvan : ∀ i : ℤ, t ≤ i → IsZero ((DerivedCategory.homologyFunctor
      (supDiff U V hT).toScheme.Modules i).obj ((derivedRestrict (supDiff U V hT).ι).obj F))) :
    Approx X T F m := by
  obtain ⟨hqc, hpc, hsupp⟩ := hF
  obtain ⟨P, hP, hPT, α, hα⟩ := hrV ((derivedRestrict V.ι).obj F)
    ⟨fun i ↦ derivedCategoryB_derivedRestrict V.ι F hqc i,
      isPseudoCoherentFrom_derivedRestrict V F (m - rV) (hpc.mono hc), fun i x hi hx ↦ by
        refine IsZero.of_iso ?_ (stalkHomologyDerivedRestrictIso V.ι F i x)
        by_cases hxT : V.ι.base x ∈ T
        · exact isZero_stalk_homology_of_isZero_homology_derivedRestrict _ F i
            (hvan i (htr.trans hi)) (Or.inl (not_not.1 fun hxU ↦ hx ⟨hxT, hxU⟩))
        · exact hsupp i _ (hc.trans hi) hxT⟩
  refine approx_of_approx_restrict (supDiff U V hT) V (supDiff_sup_eq_top hT hUV) T
    (fun x ↦ mem_supDiff_of_notMem hT hUV) F m (fun i hi ↦ hvan i (htm.trans hi)) P hP
    (fun i x hx ↦ hPT i x fun hxT' ↦ ?_) α hα
  rcases hx with hxU | hxVt
  exacts [hxT'.2 hxU, hxVt.2 hxT'.1]

/-- The third object of a distinguished triangle whose first object is perfect and supported on `T`
has the property `SupportedFrom X T c` if the second has it. -/
private theorem supportedFrom_obj₃_of_distinguished {X : Scheme.{u}} {T : Set X} {c : ℤ}
    (S : Triangle (DerivedCategory X.Modules)) (hS : S ∈ distTriang (DerivedCategory X.Modules))
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) S.obj₁)
    (hPT : ∀ (i : ℤ) (x : X), x ∉ T → IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules i).obj S.obj₁).val.presheaf) x))
    (h : SupportedFrom X T c S.obj₂) : SupportedFrom X T c S.obj₃ := by
  have hpc : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) S.obj₁ :=
    RingedSpace.IsPerfect.isPseudoCoherent hP
  refine ⟨(DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ext_of_isTriangulatedClosed₃ _ hS
        (isQuasicoherentDerived_of_isPseudoCoherent X S.obj₁ hpc) h.1,
    RingedSpace.isPseudoCoherentFrom_obj₃_of_distinguished c _ hS
      (by obtain ⟨K, hK, e⟩ := hpc; exact ⟨K, hK _, e⟩) h.2.1, fun i x hi hx ↦ ?_⟩
  exact isZero_stalk_homology_obj₃_of_distinguished X.ringCatSheaf T c _ hS hPT
    (fun j hj y hy ↦ h.2.2 j y hj hy) i hi x hx

/-- Suppose that approximation in the degree `t` holds on `U` for `T ∩ U` with the integer `r_U`.
Let `F` have the property `SupportedFrom X T c` with `c ≤ t - r_U` and `c ≤ t`. If the cohomology of
`F` vanishes on `W = U ∪ (V ∖ T)` above the degree `t`, then there is a distinguished triangle
`R ⟶ F ⟶ F' ⟶ R[1]` with `R` perfect and supported on `T` such that the cohomology of `F'` vanishes
on `W` from the degree `t` on. -/
private theorem exists_distTriang_isZero_homology_restrict {X : Scheme.{u}} {U V : X.Opens}
    {T : Set X} (hT : IsClosed T) (hUV : U ⊔ V = ⊤) (hV : IsAffineOpen V)
    (hUVc : IsCompact ((U : Set X) ∩ V)) (hTc : IsRetrocompact Tᶜ) {rU c t : ℤ}
    (hrU : ∀ E, SupportedFrom U.toScheme (U.ι.base ⁻¹' T) (t - rU) E →
      Approx U.toScheme (U.ι.base ⁻¹' T) E t) (hc : c ≤ t - rU) (hct : c ≤ t)
    {F : DerivedCategory X.Modules} (hF : SupportedFrom X T c F)
    (hvan : ∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor
      (supDiff U V hT).toScheme.Modules i).obj ((derivedRestrict (supDiff U V hT).ι).obj F))) :
    ∃ (R F' : DerivedCategory X.Modules) (φ : R ⟶ F) (v : F ⟶ F') (w : F' ⟶ R⟦(1 : ℤ)⟧),
      Triangle.mk φ v w ∈ distTriang (DerivedCategory X.Modules) ∧
        DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) R ∧
        (∀ (i : ℤ) (x : X), x ∉ T → IsZero (TopCat.Presheaf.stalk (X := X)
          (((DerivedCategory.homologyFunctor X.Modules i).obj R).val.presheaf) x)) ∧
        ∀ i : ℤ, t ≤ i → IsZero ((DerivedCategory.homologyFunctor
          (supDiff U V hT).toScheme.Modules i).obj
            ((derivedRestrict (supDiff U V hT).ι).obj F')) := by
  obtain ⟨hqc, hpc, hsupp⟩ := hF
  obtain ⟨P, hP, hPT, a, ha⟩ := hrU ((derivedRestrict U.ι).obj F)
    ⟨fun i ↦ derivedCategoryB_derivedRestrict U.ι F hqc i,
      isPseudoCoherentFrom_derivedRestrict U F (t - rU) (hpc.mono hc),
      fun i x hi hx ↦ (hsupp i (U.ι.base x) (hc.trans hi) hx).of_iso
        (stalkHomologyDerivedRestrictIso U.ι F i x)⟩
  obtain ⟨A, γ, hA, hAT, hγ⟩ := exists_extension_approximatesFrom U
    (V ⊓ ⟨Tᶜ, hT.isOpen_compl⟩) T (fun _ hx ↦ hx.2) F t
    (fun i x hi hx ↦ hsupp i x (hct.trans hi) hx) P hP (fun i x hx ↦ hPT i x hx) a ha
  obtain ⟨R, φ, hR, hRT, hcone⟩ := exists_isPerfect_cone (supDiff U V hT) V
    (supDiff_sup_eq_top hT hUV) hV (isCompact_supDiff_inter hT hV hUVc hTc) T
    (fun x ↦ mem_supDiff_of_notMem hT hUV) F hqc t hvan A hA hAT γ hγ
  obtain ⟨F', v, w, h⟩ := distinguished_cocone_triangle φ
  exact ⟨R, F', φ, v, w, h, hR, hRT, hcone F' v w h⟩

/-- If the first object of a distinguished triangle is perfect and supported on `T`, and
approximation holds for `T` and the third object, then it holds for `T` and the second. -/
private theorem approx_obj₂_of_distinguished {X : Scheme.{u}} {T : Set X} {m : ℤ}
    (S : Triangle (DerivedCategory X.Modules)) (hS : S ∈ distTriang (DerivedCategory X.Modules))
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) S.obj₁)
    (hPT : ∀ (i : ℤ) (x : X), x ∉ T → IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules i).obj S.obj₁).val.presheaf) x))
    (h : Approx X T S.obj₃ m) : Approx X T S.obj₂ m := by
  obtain ⟨R, hR, hRT, α, hα⟩ := h
  obtain ⟨Q, u, v, hQ, ψ, hψ⟩ := DerivedCategory.exists_approximatesFrom_of_triangle _ hS m α hα
  exact ⟨Q, DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₂_of_distinguished _ hQ hP hR,
    fun i x hx ↦ AlgebraicGeometry.isZero_stalk_homology_obj₂_of_distinguished X.ringCatSheaf
      T _ hQ hPT hRT i x hx, ψ, hψ⟩

/-- Suppose that approximation holds on `U` with the integer `r_U ≤ s_U` for `T ∩ U`, and on `V`
with `r_V ≤ s_V` for `T ∖ U`, where `s_U, s_V ≥ 0`. Let `F` have quasi-coherent cohomology, be
`(m - (s_U + s_V))`-pseudo-coherent and have cohomology supported on `T` in the degrees
`≥ m - (s_U + s_V)`. If the cohomology of `F` vanishes on `W = U ∪ (V ∖ T)` in the degrees
`≥ m - s_V + n`, then approximation holds for `(T, F, m)`. -/
private theorem approx_of_isZero_homology_restrict_of_le {X : Scheme.{u}} {U V : X.Opens}
    {T : Set X} (hT : IsClosed T) (hUV : U ⊔ V = ⊤) (hV : IsAffineOpen V)
    (hUVc : IsCompact ((U : Set X) ∩ V)) (hTc : IsRetrocompact Tᶜ) {rU rV sU sV : ℤ}
    (hrU : ∀ E m, SupportedFrom U.toScheme (U.ι.base ⁻¹' T) (m - rU) E →
      Approx U.toScheme (U.ι.base ⁻¹' T) E m)
    (hrV : ∀ E m, SupportedFrom V.toScheme (V.ι.base ⁻¹' (T ∩ (U : Set X)ᶜ)) (m - rV) E →
      Approx V.toScheme (V.ι.base ⁻¹' (T ∩ (U : Set X)ᶜ)) E m)
    (hsU : rU ≤ sU) (hsU₀ : 0 ≤ sU) (hsV : rV ≤ sV) (hsV₀ : 0 ≤ sV) {m : ℤ} (n : ℕ) :
    ∀ F : DerivedCategory X.Modules, SupportedFrom X T (m - (sU + sV)) F →
      (∀ i : ℤ, m - sV + n ≤ i → IsZero ((DerivedCategory.homologyFunctor
        (supDiff U V hT).toScheme.Modules i).obj
          ((derivedRestrict (supDiff U V hT).ι).obj F))) → Approx X T F m := by
  induction n with
  | zero =>
    exact fun F hF hvan ↦ approx_of_isZero_homology_restrict hT hUV (hrV · m) (by lia) hF
      (by lia) (by lia) hvan
  | succ n ih =>
    intro F hF hvan
    obtain ⟨R, F', φ, v, w, hS, hR, hRT, hF'⟩ := exists_distTriang_isZero_homology_restrict hT hUV
      hV hUVc hTc (t := m - sV + n) (hrU · _) (by lia) (by lia) hF
      (fun i hi ↦ hvan i (by push_cast; lia))
    exact approx_obj₂_of_distinguished _ hS hR hRT
      (ih F' (supportedFrom_obj₃_of_distinguished _ hS hR hRT hF) hF')

/-- Let `X = U ∪ V` with `U` quasi-compact, `V` affine and `U ∩ V` quasi-compact. If approximation
by perfect complexes holds on `U`, then it holds on `X`. -/
@[stacks 08ER]
theorem hasApproximationByPerfectComplexes_of_sup_affine {X : Scheme.{u}} (U V : X.Opens)
    (hUV : U ⊔ V = ⊤) (hU : IsCompact (U : Set X)) (hV : IsAffineOpen V)
    (hUVc : IsCompact ((U : Set X) ∩ V)) (h : HasApproximationByPerfectComplexes U.toScheme) :
    HasApproximationByPerfectComplexes X := by
  rw [hasApproximationByPerfectComplexes_iff_locallySmall] at h ⊢
  intro T hT hTc
  obtain ⟨rU, hrU⟩ := h (U.ι.base ⁻¹' T) (hT.preimage U.ι.isOpenEmbedding.continuous)
    (by rw [← Set.preimage_compl]; exact hTc.preimage_of_isOpenEmbedding U.ι.isOpenEmbedding)
  have : IsAffine V.toScheme := hV
  obtain ⟨rV, hrV⟩ := (hasApproximationByPerfectComplexes_iff_locallySmall V.toScheme).1
    (hasApproximationByPerfectComplexes_of_isAffine V.toScheme) (V.ι.base ⁻¹' (T ∩ (U : Set X)ᶜ))
    ((hT.inter U.isOpen.isClosed_compl).preimage V.ι.isOpenEmbedding.continuous)
    (isRetrocompact_compl_preimage_inter_compl hV hUVc hTc)
  refine ⟨max rU 0 + max rV 0, fun E m hqc hpc hsupp ↦ ?_⟩
  have : CompactSpace (supDiff U V hT).toScheme :=
    isCompact_iff_compactSpace.mp (isCompact_supDiff hT hU hV hTc)
  obtain ⟨b, hb⟩ := RingedSpace.exists_isZero_homology_of_isPseudoCoherentFrom
    (X := (supDiff U V hT).toScheme.toRingedSpace) ((derivedRestrict (supDiff U V hT).ι).obj E)
    (m - (max rU 0 + max rV 0)) (isPseudoCoherentFrom_derivedRestrict _ E _ hpc)
  have hn := Int.self_le_toNat (b - (m - max rV 0))
  exact approx_of_isZero_homology_restrict_of_le hT hUV hV hUVc hTc
    (fun E m hE ↦ hrU E m hE.1 hE.2.1 hE.2.2) (fun E m hE ↦ hrV E m hE.1 hE.2.1 hE.2.2)
    (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _) _ E ⟨hqc, hpc, hsupp⟩
    fun i hi ↦ hb i (by linarith)

/-- Approximation by perfect complexes holds on every quasi-compact and quasi-separated scheme. -/
@[stacks 08ES]
theorem hasApproximationByPerfectComplexes (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] : HasApproximationByPerfectComplexes X := by
  refine hasApproximationByPerfectComplexes_of_iso X.topIso.symm
    (DCAG.AlgebraicGeometry.InductionPrinciple.induction_top
      (fun W : X.Opens ↦ HasApproximationByPerfectComplexes W.toScheme)
      (fun W hW ↦ by
        have : IsAffine W.toScheme := hW
        exact hasApproximationByPerfectComplexes_of_isAffine W.toScheme)
      (fun U V hU hV hPU _ _ ↦ ?_))
  let S := U ⊔ V
  have himage : ∀ O : X.Opens, O ≤ S → S.ι ''ᵁ (S.ι ⁻¹ᵁ O) = O := fun O hO ↦ by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 hO
  have hcompact : ∀ O : X.Opens, IsCompact (O : Set X) → O ≤ S →
      IsCompact ((S.ι ⁻¹ᵁ O : S.toScheme.Opens) : Set S.toScheme) := fun O hO hOS ↦ by
    rw [S.ι.isOpenEmbedding.isEmbedding.isCompact_iff, ← Scheme.Hom.coe_image, himage O hOS]
    exact hO
  have : IsAffine V.toScheme := hV
  have hV' : IsAffineOpen (S.ι ⁻¹ᵁ V) :=
    IsAffine.of_isIso (S.ι.isoImage (S.ι ⁻¹ᵁ V) ≪≫ X.isoOfEq (himage V le_sup_right)).hom
  refine hasApproximationByPerfectComplexes_of_sup_affine (S.ι ⁻¹ᵁ U) (S.ι ⁻¹ᵁ V) ?_
    (hcompact U hU le_sup_left) hV' ?_
    (hasApproximationByPerfectComplexes_of_iso
      (S.ι.isoImage (S.ι ⁻¹ᵁ U) ≪≫ X.isoOfEq (himage U le_sup_left)) hPU)
  · exact eq_top_iff.2 fun y _ ↦ y.2
  · exact hcompact (U ⊓ V) (hU.inter_of_isOpen hV.isCompact U.isOpen V.isOpen)
      (inf_le_left.trans le_sup_left)

end AlgebraicGeometry.PerfectApproximation
