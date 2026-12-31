/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/FilteredColimits/SectionsOnALocallySmallSite.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Recovery21/FilteredColimitsAndCohomology.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Recovery21/FiniteCoveringsWithIntersections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files joined; one theorem for
locally small sites; shorter proofs with the general theorem on filtered colimits of a delta
functor; docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings
public import Preliminaries.CohomologyOnSites.FilteredColimits.EquivalentSites
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.DerivedCategories.DerivedCategory.SheafSectionsRightDerived
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.SitesAndSheaves.SheafComposeColimits
import Preliminaries.Tags.StacksAttribute

/-!
# Filtered colimits and the cohomology over an object of a site

Let `B` be a set of objects of a site such that the coverings of an object of `B` have finite
refinements with all fibre products in `B`.  Then the cohomology over an object of `B` commutes with
filtered colimits of abelian sheaves.

## Main definitions

* `DCAG.Cohomology.HasIntersectionsIn`: a finite family whose fibre products lie in `B`.

## Main results

* `DCAG.Cohomology.isIso_colimit_post_rightDerived_sheafSections_largeCoefficients`: the theorem.
* `DCAG.Cohomology.exists_widePullback_in`: `B` has the finite fibre products over its objects if it
  has the fibre products of two objects.

## References

* [Stacks Project, Tag 0739](https://stacks.math.columbia.edu/tag/0739)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe z t v u

namespace DCAG.Cohomology

/-! ### Families with fibre products in a set of objects -/

section Families

variable {C : Type u} [Category.{v} C]

/-- A finite family `{Xᵢ ⟶ U}` such that `U`, the objects `Xᵢ` and the fibre products of finitely
many of them over `U` lie in `B`. -/
def HasIntersectionsIn (B : Set C) {U : C} (E : PreZeroHypercover.{t} U) : Prop :=
  Finite E.I₀ ∧ B U ∧ (∀ i, B (E.X i)) ∧
    ∀ (n : ℕ) (a : Fin (n + 1) → E.I₀),
      ∃ t : WidePullbackCone (fun i ↦ E.f (a i)), Nonempty (IsLimit t) ∧ B t.pt

/-- The fibre product of `n + 1` objects over `U` is that of the first one and of the fibre product
of the others. -/
private lemma exists_isLimit_widePullback_succ {U : C} {n : ℕ} {Y : Fin (n + 1) → C}
    {f : ∀ i, Y i ⟶ U} {t : WidePullbackCone fun i : Fin n ↦ f i.succ} (ht : IsLimit t) {q : C}
    {a : q ⟶ Y 0} {b : q ⟶ t.pt} (hp : IsPullback a b (f 0) t.base) :
    ∃ s : WidePullbackCone f, Nonempty (IsLimit s) ∧ s.pt = q := by
  let tail (c : WidePullbackCone f) : c.pt ⟶ t.pt :=
    WidePullbackCone.IsLimit.lift ht c.base (fun i ↦ c.π i.succ) (fun i ↦ c.condition i.succ)
  have htail (c : WidePullbackCone f) : tail c ≫ t.base = c.base :=
    WidePullbackCone.IsLimit.lift_base _ _ _ _
  have htailπ (c : WidePullbackCone f) (i : Fin n) : tail c ≫ t.π i = c.π i.succ :=
    WidePullbackCone.IsLimit.lift_π _ _ _ _ _
  let π (i : Fin (n + 1)) : q ⟶ Y i := Fin.cases a (fun i ↦ b ≫ t.π i) i
  have hπ (i) : π i ≫ f i = a ≫ f 0 := by
    refine Fin.cases rfl (fun i ↦ ?_) i
    change (b ≫ t.π i) ≫ f i.succ = _
    rw [Category.assoc, t.condition, hp.w]
  refine ⟨WidePullbackCone.mk (a ≫ f 0) π hπ, ⟨WidePullbackCone.IsLimit.mk _
    (fun c ↦ hp.lift (c.π 0) (tail c) ((c.condition 0).trans (htail c).symm)) (fun c ↦ ?_)
    (fun c i ↦ ?_) fun c (m : c.pt ⟶ q) hm hm' ↦ ?_⟩, rfl⟩
  · exact (hp.lift_fst_assoc _ _ _ _).trans (c.condition 0)
  · refine Fin.cases (hp.lift_fst _ _ _) (fun i ↦ ?_) i
    exact (hp.lift_snd_assoc _ _ _ _).trans (htailπ c i)
  · refine hp.hom_ext ((hm' 0).trans (hp.lift_fst _ _ _).symm) ?_
    rw [hp.lift_snd]
    refine WidePullbackCone.IsLimit.hom_ext ht ?_ fun i ↦ ?_
    · rw [htail, Category.assoc, ← hp.w]
      exact hm
    · exact (Category.assoc _ _ _).trans ((hm' i.succ).trans (htailπ c i).symm)

/-- If `B` has the fibre products of two of its objects over a third, then it has the fibre products
of finitely many of its objects over another one. -/
theorem exists_widePullback_in (B : Set C)
    (hpb : ∀ {U V W : C} (f : U ⟶ W) (g : V ⟶ W),
      B U → B V → B W → ∃ t : PullbackCone f g, Nonempty (IsLimit t) ∧ B t.pt)
    {U : C} (hU : B U) (n : ℕ) (Y : Fin n → C) (f : ∀ i, Y i ⟶ U) (hY : ∀ i, B (Y i)) :
    ∃ t : WidePullbackCone f, Nonempty (IsLimit t) ∧ B t.pt := by
  induction n with
  | zero =>
    exact ⟨WidePullbackCone.mk (𝟙 U) (fun i ↦ i.elim0) (fun i ↦ i.elim0),
      ⟨WidePullbackCone.IsLimit.mk _ (fun s ↦ s.base) (fun s ↦ Category.comp_id _)
        (fun s i ↦ i.elim0) (fun s m hm _ ↦ (Category.comp_id m).symm.trans hm)⟩, hU⟩
  | succ n ih =>
    obtain ⟨t, ⟨ht⟩, htB⟩ := ih (fun i ↦ Y i.succ) (fun i ↦ f i.succ) (fun i ↦ hY i.succ)
    obtain ⟨q, ⟨hq⟩, hqB⟩ := hpb (f 0) t.base (hY 0) htB hU
    obtain ⟨s, hs, h⟩ := exists_isLimit_widePullback_succ ht (IsPullback.of_isLimit hq)
    exact ⟨s, hs, h ▸ hqB⟩

/-- A finite family `{Xᵢ ⟶ U}` such that the products of finitely many of the `Xᵢ` in the category
of objects over `U` exist and satisfy `P`. -/
private def HasProductsIn (P : C → Prop) {U : C} (E : PreZeroHypercover.{t} U) : Prop :=
  Finite E.I₀ ∧ ∀ (n : ℕ) (a : Fin (n + 1) → E.I₀),
    ∃ t : Fan (fun i ↦ Over.mk (E.f (a i))), Nonempty (IsLimit t) ∧ P t.pt.left

private lemma HasIntersectionsIn.hasProductsIn {B : Set C} {U : C} {E : PreZeroHypercover.{t} U}
    (h : HasIntersectionsIn B E) : HasProductsIn B E := by
  refine ⟨h.1, fun n a ↦ ?_⟩
  obtain ⟨t, ⟨ht⟩, hB⟩ := h.2.2.2 n a
  refine ⟨Fan.mk (Over.mk t.base) fun i ↦ Over.homMk (t.π i) (t.condition i),
    ⟨Fan.IsLimit.mk _ (fun s ↦ Over.homMk (WidePullbackCone.IsLimit.lift ht s.pt.hom
      (fun i ↦ (s.proj i).left) fun i ↦ Over.w (s.proj i)) ?_) ?_ ?_⟩, hB⟩
  · exact WidePullbackCone.IsLimit.lift_base ht _ _ _
  · intro s i
    ext
    exact WidePullbackCone.IsLimit.lift_π ht _ _ _ i
  · intro s m hm
    ext
    refine WidePullbackCone.IsLimit.hom_ext ht ?_ fun i ↦ ?_
    · exact (Over.w m).trans (WidePullbackCone.IsLimit.lift_base ht _ _ _).symm
    · exact (congrArg (·.left) (hm i)).trans
        (WidePullbackCone.IsLimit.lift_π ht s.pt.hom (fun i ↦ (s.proj i).left) _ i).symm

/-- Families with products in a set of objects are preserved by an equivalence of the categories of
objects over the targets. -/
private lemma HasProductsIn.map {D : Type*} [Category* D] {P : C → Prop} {Q : D → Prop} {U : C}
    {V : D} {E : PreZeroHypercover.{t} U} (h : HasProductsIn P E) (Φ : Over U ⥤ Over V)
    [Φ.IsEquivalence] (hΦ : ∀ X : Over U, P X.left → Q (Φ.obj X).left) {ι : Type*} [Finite ι]
    (r : ι → E.I₀) (Y : ι → D) (f : ∀ i, Y i ⟶ V)
    (hf : ∀ i, Over.mk (f i) = Φ.obj (Over.mk (E.f (r i)))) :
    HasProductsIn Q (⟨ι, Y, f⟩ : PreZeroHypercover V) := by
  refine ⟨‹Finite ι›, fun n a ↦ ?_⟩
  obtain ⟨t, ⟨ht⟩, hP⟩ := h.2 n (r ∘ a)
  rw [show (fun i ↦ Over.mk (f (a i))) = fun i ↦ Φ.obj (Over.mk (E.f (r (a i)))) from
    funext fun i ↦ hf (a i)]
  exact ⟨Fan.mk (Φ.obj t.pt) fun i ↦ Φ.map (t.proj i), ⟨isLimitFanMkObjOfIsLimit Φ _ t.proj
    (ht.ofIsoLimit (Fan.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm))⟩, hΦ _ hP⟩

/-- If `P` is invariant under isomorphisms, then the products satisfy it for each choice of them. -/
private lemma HasProductsIn.prop_of_isLimit {P : C → Prop} (hP : ∀ U V, (U ≅ V) → P U → P V)
    {U : C} {E : PreZeroHypercover.{t} U} (h : HasProductsIn P E) (n : ℕ)
    (a : Fin (n + 1) → E.I₀) {t : Fan fun i ↦ Over.mk (E.f (a i))} (ht : IsLimit t) :
    P t.pt.left :=
  let ⟨_, ⟨hs⟩, h⟩ := h.2 n a
  hP _ _ ((Over.forget U).mapIso (hs.conePointUniqueUpToIso ht)) h

/-- If `P` is invariant under isomorphisms, then the members of the family satisfy it. -/
private lemma HasProductsIn.prop {P : C → Prop} (hP : ∀ U V, (U ≅ V) → P U → P V) {U : C}
    {E : PreZeroHypercover.{t} U} (h : HasProductsIn P E) (i : E.I₀) : P (E.X i) :=
  h.prop_of_isLimit hP 0 (fun _ ↦ i) (t := Fan.mk (Over.mk (E.f i)) fun _ ↦ 𝟙 _)
    (Fan.IsLimit.mk _ (fun s ↦ s.proj 0)
      (fun _ j ↦ (Category.comp_id _).trans (congrArg _ (Fin.fin_one_eq_zero j).symm))
      fun _ m hm ↦ (Category.comp_id m).symm.trans (hm 0))

private lemma HasProductsIn.exists_isPullback {P : C → Prop} {U : C} {E : PreZeroHypercover.{t} U}
    (h : HasProductsIn P E) (i j : E.I₀) :
    ∃ (W : C) (p : W ⟶ E.X i) (q : W ⟶ E.X j), IsPullback p q (E.f i) (E.f j) ∧ P W := by
  obtain ⟨t, ⟨ht⟩, hP⟩ := h.2 1 (Fin.cons i fun _ ↦ j)
  let c (s : PullbackCone (E.f i) (E.f j)) (k : Fin 2) : Over.mk (s.fst ≫ E.f i) ⟶
      Over.mk (E.f ((Fin.cons i fun _ ↦ j : Fin 2 → E.I₀) k)) :=
    Fin.cases (Over.homMk s.fst) (fun _ ↦ Over.homMk s.snd s.condition.symm) k
  refine ⟨_, (t.proj 0).left, (t.proj 1).left,
    ⟨⟨(Over.w (t.proj 0)).trans (Over.w (t.proj 1)).symm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ (Fan.IsLimit.lift ht (c s)).left) (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₁ h₂ ↦ ?_⟩⟩, hP⟩
  · exact congrArg (·.left) (Fan.IsLimit.fac ht (c s) 0)
  · exact congrArg (·.left) (Fan.IsLimit.fac ht (c s) 1)
  · have hm : m ≫ t.pt.hom = s.fst ≫ E.f i := (congrArg (m ≫ ·) (Over.w (t.proj 0)).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.f i) h₁))
    refine congrArg (·.left) (Fan.IsLimit.hom_ext ht (Over.homMk m hm : Over.mk _ ⟶ t.pt) _
      fun k ↦ ?_)
    rw [Fan.IsLimit.fac]
    ext
    fin_cases k
    exacts [h₁, h₂]

end Families

/-! ### Sections over an object -/

section Sections

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {P : C → Prop}
  {I : Type u} [SmallCategory I] [IsFiltered I]

/-- Every covering of an object with the property `P` has a finite refinement with products that
satisfy `P`. -/
private def HasCoveringsIn (P : C → Prop) : Prop :=
  ∀ U, P U → ∀ S ∈ J U, ∃ E : PreZeroHypercover.{u} U,
    HasProductsIn P E ∧ E.sieve₀ ∈ J U ∧ E.sieve₀ ≤ S

/-- The sections over an object with finite coverings as above commute with filtered colimits. -/
private lemma preservesColimitsOfShape_sheafSections (hP : HasCoveringsIn J P) {U : C} (hU : P U) :
    PreservesColimitsOfShape I ((sheafSections J Ab.{u}).obj (op U)) := by
  refine ⟨fun {F} ↦ ?_⟩
  let V := sheafCompose J (forget Ab.{u})
  let T := (sheafSections J (Type u)).obj (op U)
  have hqc (W) (hW : P W) : J.IsQuasiCompactObject W := fun E hE ↦ by
    obtain ⟨E', hE', h, hle⟩ := hP W hW _ hE
    choose s α hα using fun c ↦ (Sieve.mem_ofArrows_iff _ _ _).1 (hle _ (E'.sieve₀_f c))
    have := hE'.1
    exact ⟨E', ⟨s, α, fun c ↦ (hα c).symm⟩, h, Set.finite_range _⟩
  have hT : IsIso (colimit.post (F ⋙ V) T) := (isIso_iff_bijective _).2 <|
    (Sheaf.injective_and_bijective_colimit_post_sheafSections J (F ⋙ V) U).2.2.2 fun S hS ↦ by
      obtain ⟨E, hE, h, hle⟩ := hP U hU S hS
      refine ⟨E, hE.1, h, hle, fun i j ↦ ?_⟩
      obtain ⟨W, p, q, hpq, hW⟩ := hE.exists_isPullback i j
      exact ⟨W, p, q, hpq, hqc W hW⟩
  have : PreservesColimit (F ⋙ V) T := preservesColimit_of_isIso_post _ _
  have : PreservesColimitsOfShape I V := preservesColimitsOfShape_sheafCompose J (forget Ab.{u}) I
  have : PreservesColimit F ((sheafSections J Ab.{u}).obj (op U) ⋙ forget Ab.{u}) :=
    inferInstanceAs (PreservesColimit F (V ⋙ T))
  have : ReflectsColimit (F ⋙ (sheafSections J Ab.{u}).obj (op U)) (forget Ab.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  exact preservesColimit_of_reflects_of_preserves _ (forget Ab.{u})

/-- The Čech complex of a family with products in `P` commutes with filtered colimits. -/
private lemma preservesColimitsOfShape_cechComplex (hP : HasCoveringsIn J P) {U : C}
    {E : PreZeroHypercover.{u} U} (hE : HasProductsIn P E)
    [∀ (n : ℕ) (a : Fin (n + 1) → E.I₀), HasProduct fun i ↦ Over.mk (E.f (a i))]
    (hE' : ∀ (n : ℕ) (a : Fin (n + 1) → E.I₀), P (∏ᶜ fun i ↦ Over.mk (E.f (a i))).left) :
    PreservesColimitsOfShape I (sheafToPresheaf J Ab.{u} ⋙ DCAG.CechSite.cechComplexFunctor E) := by
  have := hE.1
  refine HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n ↦ ?_
  let L : Sheaf J Ab.{u} ⥤ Discrete (Fin (n + 1) → E.I₀) ⥤ Ab.{u} :=
    { obj G := Discrete.functor fun a ↦
        G.obj.obj (op (∏ᶜ fun i ↦ Over.mk (E.f (a i))).left)
      map φ := Discrete.natTrans fun a ↦ φ.hom.app _ }
  have : PreservesColimitsOfShape I L := preservesColimitsOfShape_of_evaluation _ _ fun a ↦
    preservesColimitsOfShape_sheafSections J hP (hE' n a.as)
  have : PreservesColimitsOfShape I (lim : (Discrete (Fin (n + 1) → E.I₀) ⥤ Ab.{u}) ⥤ Ab.{u}) :=
    (preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim _ _ _).2 inferInstance
  exact inferInstanceAs (PreservesColimitsOfShape I (L ⋙ lim))

/-- The higher Čech cohomology of a filtered colimit of injective sheaves is zero for a family with
products in `P`. -/
private lemma isZero_cechCohomology_colimit_of_injective (hP : HasCoveringsIn J P) {U : C}
    {E : PreZeroHypercover.{u} U} (hE : HasProductsIn P E)
    [∀ (n : ℕ) (a : Fin (n + 1) → E.I₀), HasProduct fun i ↦ Over.mk (E.f (a i))]
    (hE' : ∀ (n : ℕ) (a : Fin (n + 1) → E.I₀), P (∏ᶜ fun i ↦ Over.mk (E.f (a i))).left)
    (F : I ⥤ Sheaf J Ab.{u}) (hF : ∀ i, Injective (F.obj i)) {k : ℕ} (hk : 0 < k) :
    IsZero (((sheafToPresheaf J Ab.{u} ⋙ DCAG.CechSite.cechComplexFunctor E) ⋙
      HomologicalComplex.homologyFunctor Ab.{u} (ComplexShape.up ℕ) k).obj (colimit F)) := by
  have := preservesColimitsOfShape_cechComplex (I := I) J hP hE hE'
  have := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := Ab.{u}) (J := I)
    (ComplexShape.up ℕ) k
  let T := (sheafToPresheaf J Ab.{u} ⋙ DCAG.CechSite.cechComplexFunctor E) ⋙
    HomologicalComplex.homologyFunctor Ab.{u} (ComplexShape.up ℕ) k
  refine (IsZero.iff_id_eq_zero _).2 ((isColimitOfPreserves T (colimit.isColimit F)).hom_ext
    fun i ↦ IsZero.eq_of_src ?_ _ _)
  have := hF i
  have : Injective (F.obj i).obj :=
    (sheafificationAdjunction J Ab.{u}).map_injective (F.obj i) inferInstance
  exact DCAG.CechSite.isZero_cechCohomology_of_injective.{u, u, u, u} E (F.obj i).obj k hk

/-- The higher cohomology of a filtered colimit of injective sheaves over an object with finite
coverings as above is zero. -/
private lemma isZero_rightDerived_colimit_of_injective (hP : HasCoveringsIn J P)
    [EnoughInjectives (Sheaf J Ab.{u})] (hP' : ∀ U V, (U ≅ V) → P U → P V)
    (F : I ⥤ Sheaf J Ab.{u}) (hF : ∀ i, Injective (F.obj i)) (U : C) (hU : P U) (n : ℕ) :
    IsZero ((((sheafSections J Ab.{u}).obj (op U)).rightDerived (n + 1)).obj (colimit F)) := by
  let Cov (V : C) : Set { E : PreZeroHypercover.{u} V // E.sieve₀ ∈ J V } :=
    {E | P V ∧ HasProductsIn P E.1}
  have hprod {V} (E) (hE : E ∈ Cov V) (n : ℕ) (a : Fin (n + 1) → E.1.I₀) :
      HasProduct fun i ↦ Over.mk (E.1.f (a i)) :=
    let ⟨t, ⟨ht⟩, _⟩ := hE.2.2 n a
    ⟨⟨t, ht⟩⟩
  have hprod' {V} (E) (hE : E ∈ Cov V) (n : ℕ) (a : Fin (n + 1) → E.1.I₀) :
      have := hprod E hE
      P (∏ᶜ fun i ↦ Over.mk (E.1.f (a i))).left :=
    have := hprod E hE
    hE.2.prop_of_isLimit hP' n a (limit.isLimit _)
  refine IsZero.of_iso ?_ (SiteSections.cohomologyIsoRightDerivedSections J _ (n + 1) U).symm
  refine DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero J {V | P V} Cov hprod ?_ ?_
    _ ?_ U hU (n + 1) n.succ_pos
  · exact fun {V} E hE ↦ ⟨hE.1, hE.2.prop hP', hprod' E hE⟩
  · intro V hV S hS
    obtain ⟨E, hE, h, hle⟩ := hP V hV S hS
    exact ⟨⟨E, h⟩, ⟨hV, hE⟩, hle⟩
  · intro V E hE k hk
    have := hprod E hE
    exact isZero_cechCohomology_colimit_of_injective J hP hE.2 (hprod' E hE) F hF hk

/-- The cohomology over an object with finite coverings as above commutes with filtered colimits, on
a small site. -/
private lemma isIso_colimit_post_rightDerived_sheafSections_small (hP : HasCoveringsIn J P)
    [EnoughInjectives (Sheaf J Ab.{u})] (hP' : ∀ U V, (U ≅ V) → P U → P V)
    (F : I ⥤ Sheaf J Ab.{u}) (U : C) [((sheafSections J Ab.{u}).obj (op U)).Additive] (hU : P U)
    (p : ℕ) :
    IsIso (colimit.post F (((sheafSections J Ab.{u}).obj (op U)).rightDerived p)) := by
  let G := (sheafSections J Ab.{u}).obj (op U)
  let := HasDerivedCategory.standard (Sheaf J Ab.{u})
  let := HasDerivedCategory.standard Ab.{u}
  have : PreservesFiniteLimits G := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf J Ab.{u} ⋙ (evaluation Cᵒᵖ Ab.{u}).obj (op U)))
  have := preservesColimitsOfShape_sheafSections (I := I) J hP hU
  exact DeltaFunctor.isIso_colimit_post_of_isIso_zero
    (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G)
    (fun F ↦ Limits.isIso_colimit_post_of_natIso F G.rightDerivedZeroIsoSelf)
    (fun A hA n ↦ G.isZero_rightDerived_obj_injective_succ n A)
    (fun F hF n ↦ isZero_rightDerived_colimit_of_injective J hP hP' F hF U hU n) p F

end Sections

/-! ### Locally small sites -/

section LocallySmall

variable {C : Type u} [Category.{v} C]

/-- A locally small category is essentially small in every universe that contains it. -/
theorem essentiallySmall_asSmall : EssentiallySmall.{max z v u} C :=
  EssentiallySmall.mk' (AsSmall.equiv.{v, u, max z v u} (C := C))

attribute [local instance] essentiallySmall_asSmall

/-- Presheaves of abelian groups in a universe that contains the site have a sheafification. -/
theorem hasSheafify_largeCoefficients (J : GrothendieckTopology C) : HasSheafify J Ab.{max z v u} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{max z v u, v, u} J

attribute [local instance] hasSheafify_largeCoefficients

/-- The category of sheaves of abelian groups in a universe that contains the site has enough
injectives. -/
theorem enoughInjectives_largeCoefficients (J : GrothendieckTopology C) :
    EnoughInjectives (Sheaf J Ab.{max z v u}) :=
  (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max z v u} J Ab.{max z v u}).enoughInjectives

attribute [local instance] enoughInjectives_largeCoefficients

variable (J : GrothendieckTopology C) (B : Set C) (Cov : ∀ U : C, Set (PreZeroHypercover.{t} U))

/-- The coverings of a small category that is equivalent to `C`. -/
private lemma hasCoveringsIn_asSmall (hCov : ∀ U E, Cov U E → E.sieve₀ ∈ J U)
    (hfinite : ∀ U E, Cov U E → HasIntersectionsIn B E)
    (hcofinal : ∀ U, B U → ∀ R ∈ J U, ∃ E, Cov U E ∧ E.sieve₀ ≤ R) :
    HasCoveringsIn ((AsSmall.down : AsSmall.{max z v u} C ⥤ C).inducedTopology J)
      (fun V ↦ ∃ W, B W ∧ Nonempty (ULift.down V ≅ W)) := by
  have : (AsSmall.down : AsSmall.{max z v u} C ⥤ C).IsEquivalence :=
    (AsSmall.equiv : C ≌ AsSmall.{max z v u} C).isEquivalence_inverse
  have : (AsSmall.up : C ⥤ AsSmall.{max z v u} C).IsEquivalence :=
    (AsSmall.equiv : C ≌ AsSmall.{max z v u} C).isEquivalence_functor
  rintro V ⟨W, hW, ⟨i⟩⟩ S hS
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense] at hS
  obtain ⟨E, hE, hle⟩ := hcofinal W hW _ (J.pullback_stable i.inv hS)
  have := (hfinite W E hE).1
  let r : ULift.{max z v u} (Fin (Nat.card E.I₀)) ≃ E.I₀ :=
    Equiv.ulift.trans (Finite.equivFin E.I₀).symm
  let E' : PreZeroHypercover.{max z v u} V :=
    ⟨_, fun j ↦ ⟨E.X (r j)⟩, fun j ↦ ⟨E.f (r j) ≫ i.inv⟩⟩
  refine ⟨E', (hfinite W E hE).hasProductsIn.map (Over.map i.inv ⋙ Over.post AsSmall.up)
    (fun X hX ↦ ⟨_, hX, ⟨Iso.refl _⟩⟩) r _ _ fun _ ↦ rfl, ?_, ?_⟩
  · rw [Functor.mem_inducedTopology_iff_of_isCoverDense, ← PreZeroHypercover.sieve₀_map]
    refine J.superset_covering ?_ (J.pullback_stable i.hom (hCov W E hE))
    intro X f hf
    obtain ⟨j, g, hg⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
    obtain ⟨j, rfl⟩ := r.surjective j
    refine (Sieve.mem_ofArrows_iff _ _ _).2 ⟨j, g, ?_⟩
    exact (Iso.eq_comp_inv i).2 hg |>.trans (Category.assoc _ _ _)
  · intro X f hf
    obtain ⟨j, g, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
    refine S.downward_closed ?_ g
    rw [← Sieve.functorPullback_functorPushforward_eq (F := AsSmall.down) (S := S)]
    exact hle _ (E.sieve₀_f (r j))

/-- **Tag 0739.** Let `B` be a set of objects of a site `C` and `Cov` a set of coverings such that
every covering of an object of `B` has a refinement in `Cov`, and the coverings in `Cov` are finite
with fibre products in `B`. Then the canonical morphism `colim Hᵖ(U, Fᵢ) ⟶ Hᵖ(U, colim Fᵢ)` is an
isomorphism for `U` in `B` and every filtered system of sheaves of abelian groups. The groups lie in
a universe that contains the site. -/
@[stacks 0739]
theorem isIso_colimit_post_rightDerived_sheafSections_largeCoefficients
    (hCov : ∀ U E, Cov U E → E.sieve₀ ∈ J U) (hfinite : ∀ U E, Cov U E → HasIntersectionsIn B E)
    (hcofinal : ∀ U, B U → ∀ R ∈ J U, ∃ E, Cov U E ∧ E.sieve₀ ≤ R) (p : ℕ) (U : C) (hU : B U)
    {I : Type (max z v u)} [SmallCategory I] [IsFiltered I] (F : I ⥤ Sheaf J Ab.{max z v u}) :
    IsIso (colimit.post F (((sheafSections J Ab.{max z v u}).obj (op U)).rightDerived p)) := by
  let e : C ≌ AsSmall.{max z v u} C := AsSmall.equiv
  let K := e.inverse.inducedTopology J
  have : e.functor.IsDenseSubsite J K := inferInstance
  let R := e.functor.sheafPushforwardContinuous Ab.{max z v u} J K
  exact ColimitsOfCohomology.isIso_colimit_post_rightDerived_of_equivalences R.asEquivalence
    CategoryTheory.Equivalence.refl ((sheafSections K Ab.{max z v u}).obj (op (e.functor.obj U)))
    ((sheafSections J Ab.{max z v u}).obj (op U)) (Functor.rightUnitor _).symm p F
    (isIso_colimit_post_rightDerived_sheafSections_small K
      (hasCoveringsIn_asSmall.{z} J B Cov hCov hfinite hcofinal)
      (fun V V' i ⟨W, hW, ⟨j⟩⟩ ↦ ⟨W, hW, ⟨(e.inverse.mapIso i).symm ≪≫ j⟩⟩)
      (F ⋙ R.asEquivalence.symm.functor) (e.functor.obj U) ⟨U, hU, ⟨Iso.refl _⟩⟩ p)

end LocallySmall

end DCAG.Cohomology

end
