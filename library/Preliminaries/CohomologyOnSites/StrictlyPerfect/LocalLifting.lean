/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocalNullHomotopy.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/
LocalLiftingThroughCohomologyIsomorphisms.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/
LocalNullHomotopyOfDerivedZeroGeneral.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocalComplexMapOfARetraction.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/
LocalRepresentationOfADerivedMap.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/
LocalRepresentationOfADerivedMapGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one statement for each lemma, along
the morphisms of the site; proofs without iterated slices; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Functoriality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.Truncations
public import Preliminaries.DerivedCategories.DerivedCategory.MappingConeApproximation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapDerivedCategoryOfALeftFraction
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sites.OverMapComp

/-!
# Morphisms from strictly perfect complexes, locally

Let `R` be a sheaf of rings on a site `C`, let `U` be an object of `C`, and let `E` be a strictly
perfect complex of modules over `R|_U`. Then `E` behaves like a bounded complex of projective
modules after passing to a covering of `U`: morphisms to acyclic complexes are null-homotopic,
morphisms lift through quasi-isomorphisms up to homotopy, and the morphisms of the derived category
that start at `E` are given by morphisms of complexes.

A covering is given by a covering sieve `S` of `U`, and the statements hold along every morphism
`g : V ⟶ U` in `S`, for the restriction functor `SheafOfModules.overMap R g`.

## Main results

* `SheafOfModules.exists_coveringSieve_lift`: direct summands of finite free modules and
  epimorphisms.
* `SheafOfModules.exists_coveringSieve_homotopy_zero`,
  `SheafOfModules.exists_coveringSieve_homotopy_zero_of_acyclic`: null-homotopies.
* `SheafOfModules.exists_coveringSieve_lift_homotopy`: the lift through a morphism that is an
  isomorphism on cohomology above a degree.
* `SheafOfModules.exists_coveringSieve_Q_map`,
  `SheafOfModules.exists_coveringSieve_homotopy_zero_of_Q_map_eq_zero`: morphisms of the derived
  category.

## References

* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.LocalCokernel

universe w v u d d'

/-! ### Two lemmas on complexes -/

namespace CochainComplex

variable {A : Type*} [Category* A] [Preadditive A] {E F G : CochainComplex A ℤ}

/-- Let `α : E ⟶ F` be a morphism of complexes with `α^i = 0` for `i > n`, and let
`l : E^n ⟶ F^{n-1}` satisfy `d ∘ l = α^n`. Then `α` is homotopic to a morphism that vanishes in the
degrees `≥ n`. -/
theorem exists_homotopy_of_lift (α : E ⟶ F) (n : ℤ) (hα : ∀ i, n < i → α.f i = 0)
    (l : E.X n ⟶ F.X (n - 1)) (hl : l ≫ F.d (n - 1) n = α.f n) :
    ∃ β : E ⟶ F, Nonempty (Homotopy α β) ∧ ∀ i, n ≤ i → β.f i = 0 := by
  classical
  let h (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) : E.X i ⟶ F.X j :=
    if hi : i = n then (E.XIsoOfEq hi).hom ≫ l ≫
      (F.XIsoOfEq (by simp only [ComplexShape.up_Rel] at hij; lia)).hom else 0
  have hn (i : ℤ) (hi : n ≤ i) : (Homotopy.nullHomotopicMap' h).f i = α.f i := by
    rw [Homotopy.nullHomotopicMap'_f (k₂ := i - 1) (k₀ := i + 1) (by simp) (by simp)]
    obtain rfl | hi := hi.eq_or_lt
    · simp [h, hl]
    · simp [h, hi.ne', hα i hi, show i + 1 ≠ n by lia]
  refine ⟨α - Homotopy.nullHomotopicMap' h, ⟨Homotopy.equivSubZero.symm ?_⟩, fun i hi ↦ by
    simp [hn i hi]⟩
  exact (Homotopy.ofEq (by abel)).trans (Homotopy.nullHomotopy' h)

/-- If the composite of `α : E ⟶ F` with `F ⟶ C(f)` is null-homotopic, then `α` lifts through
`f : G ⟶ F` up to homotopy. -/
theorem exists_lift_of_homotopy_inr [HasZeroObject A] [HasBinaryBiproducts A] (α : E ⟶ F)
    (f : G ⟶ F)
    (h : Homotopy (α ≫ mappingCone.inr f) 0) :
    ∃ β : E ⟶ G, Nonempty (Homotopy (β ≫ f) α) := by
  let Q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  obtain ⟨β, hβ⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) (Q.map α)
    ((Q.map_comp _ _).symm.trans ((HomotopyCategory.quotient_map_eq_zero_iff _).2 ⟨h⟩))
  obtain ⟨β, rfl⟩ := Q.map_surjective β
  exact ⟨β, ⟨HomotopyCategory.homotopyOfEq _ _ ((Q.map_comp _ _).trans hβ.symm)⟩⟩

/-- Let `F` be exact in the degree `n`, and let `α : E ⟶ F` vanish in the degree `n + 1`. Then `α^n`
is a morphism to the cycles, and `F^{n-1}` maps onto the cycles. -/
theorem exists_epi_of_exactAt {A : Type*} [Category* A] [Abelian A] {E F : CochainComplex A ℤ}
    (α : E ⟶ F) (n : ℤ) (hF : F.ExactAt n) (hα : α.f (n + 1) = 0) :
    ∃ (Z : A) (q : F.X (n - 1) ⟶ Z) (i : Z ⟶ F.X n) (e : E.X n ⟶ Z),
      Epi q ∧ q ≫ i = F.d (n - 1) n ∧ e ≫ i = α.f n := by
  rw [F.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.exact_iff_epi_toCycles] at hF
  exact ⟨_, _, (F.sc' _ _ _).iCycles, (F.sc' (n - 1) n (n + 1)).liftCycles (α.f n)
    (by simp [hα]), hF, ShortComplex.toCycles_i _, by simp⟩

/-- A morphism of complexes `α : E ⟶ F` that is zero in the derived category factors, up to
homotopy, through an acyclic complex. -/
theorem exists_acyclic_of_Q_map_eq_zero {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{d} A] {E F : CochainComplex A ℤ} (α : E ⟶ F)
    (hα : DerivedCategory.Q.map α = 0) : ∃ (K : CochainComplex A ℤ) (β : E ⟶ K) (j : K ⟶ F),
      K.Acyclic ∧ Nonempty (Homotopy α (β ≫ j)) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have h₀ : DerivedCategory.Qh.map (q.map α) = 0 := by
    rw [← cancel_mono ((DerivedCategory.quotientCompQhIso A).hom.app F),
      DerivedCategory.quotientCompQhIso_hom_naturality]
    simp [hα]
  obtain ⟨Z, s, hs, hαs⟩ := (MorphismProperty.map_eq_iff_postcomp
    (L := DerivedCategory.Qh) (W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (q.map α) 0).1 (by rw [h₀, Functor.map_zero])
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at hs
  obtain ⟨W, g, h, hT, hW⟩ := hs
  let P := HomotopyCategory.subcategoryAcyclic A
  obtain ⟨X, β, j, hX, hβ⟩ : ∃ (X : _) (β : q.obj E ⟶ X) (j : X ⟶ q.obj F), P X ∧ q.map α = β ≫ j :=
    have ⟨β, hβ⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
      (Pretriangulated.inv_rot_of_distTriang _ hT) (q.map α)
      (by exact (by simpa using hαs : q.map α ≫ s = 0))
    ⟨_, β, _, P.le_shift (-1 : ℤ) _ hW, hβ⟩
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨β, rfl⟩ := q.map_surjective β
  obtain ⟨j, rfl⟩ := q.map_surjective j
  exact ⟨K, β, j, (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic K).1 hX,
    ⟨HomotopyCategory.homotopyOfEq _ _ (hβ.trans (q.map_comp _ _).symm)⟩⟩

end CochainComplex

/-! ### Local properties -/

/-- A property of the morphisms to `U` that holds locally on a covering of `U` holds on a covering.
-/
theorem CategoryTheory.GrothendieckTopology.exists_mem_of_locally {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {U : C} {S : Sieve U} (hS : S ∈ J U)
    (P : ∀ ⦃V : C⦄, (V ⟶ U) → Prop) (h : ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ T : Sieve V, T ∈ J V ∧ ∀ ⦃W : C⦄ (f : W ⟶ V), T f → P (f ≫ g)) :
    ∃ T : Sieve U, T ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), T g → P g := by
  choose T hT hP using h
  refine ⟨Sieve.bind S.arrows T, J.bind_covering hS hT, ?_⟩
  rintro V _ ⟨W, f, g, hg, hf, rfl⟩
  exact hP g hg f hf

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}] {U : C}

/-! ### Modules -/

/-- Let `q : G ⟶ F` be an epimorphism of modules on `C/U`. A morphism from the unit to `F` lifts to
`G` on a covering of `U`. -/
theorem exists_coveringSieve_lift_unit {F G : SheafOfModules.{w} (R.over U)} (q : G ⟶ F) [Epi q]
    (t : unit (R.over U) ⟶ F) : ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ c : unit (R.over V) ⟶ (overMap.{w} R g).obj G,
        c ≫ (overMap.{w} R g).map q = (overMapUnitIso g).inv ≫ (overMap.{w} R g).map t := by
  obtain ⟨T, hT, h⟩ := DCAG.SheafOfModules.exists_cover_preimage_of_epi q (Over.mk (𝟙 U))
    (t.val.app (op (Over.mk (𝟙 U))) (1 : (R.over U).obj.obj (op (Over.mk (𝟙 U)))))
  refine ⟨Sieve.overEquiv _ T, (J.mem_over_iff _).1 hT, fun V g hg ↦ ?_⟩
  obtain ⟨y, hy⟩ := h _ _ ((Sieve.overEquiv_iff _ _).1 hg)
  let r (Y : (Over V)ᵒᵖ) : (Over.map g).obj Y.unop ⟶ Over.mk (g ≫ (Over.mk (𝟙 U)).hom) :=
    Over.homMk Y.unop.hom
  let s : ((overMap.{w} R g).obj G).sections := PresheafOfModules.sectionsMk
    (fun Y ↦ G.val.presheaf.map (r Y).op y) fun Y Z k ↦ by
      have h : (Over.map g).map k.unop ≫ r Y = r Z := by ext; simp [r]
      exact (ConcreteCategory.congr_hom (G.val.presheaf.map_comp (r Y).op
        ((Over.map g).map k.unop).op) y).symm.trans
          (congrArg (fun f ↦ G.val.presheaf.map f.op y) h)
  refine ⟨(unitHomEquiv _).symm s, (unitHomEquiv _).injective ?_⟩
  refine PresheafOfModules.sections_ext _ _ fun Y ↦ ?_
  rw [unitHomEquiv_symm_comp, Equiv.apply_symm_apply]
  refine (PresheafOfModules.naturality_apply q.val (r Y).op y).trans ?_
  have h₁ := (F.unitHomEquiv t).property
    (Over.homMk g : Over.mk (g ≫ (Over.mk (𝟙 U)).hom) ⟶ Over.mk (𝟙 U)).op
  have h₂ := (F.unitHomEquiv t).property (r Y).op
  exact (congrArg _ (hy.trans h₁)).trans h₂

/-- Let `q : G ⟶ F` be an epimorphism of modules on `C/U`. A morphism from a finite free module to
`F` lifts to `G` on a covering of `U`. -/
theorem exists_coveringSieve_lift_free {F G : SheafOfModules.{w} (R.over U)} (q : G ⟶ F) [Epi q]
    {I : Type w} [Finite I] (t : free (R := R.over U) I ⟶ F) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ c : (overMap.{w} R g).obj (free I) ⟶ (overMap.{w} R g).obj G,
        c ≫ (overMap.{w} R g).map q = (overMap.{w} R g).map t := by
  choose S hS h using fun i ↦ exists_coveringSieve_lift_unit q (ιFree i ≫ t)
  refine ⟨⨅ i, S i, DCAG.SheafOfModules.FiniteTypeKernel.iInf_mem J S hS, fun V g hg ↦ ?_⟩
  choose c hc using fun i ↦ h i g (iInf_le S i g hg)
  have := overMap_preservesFiniteColimits (R := R) g
  let e := mapFreeIso (overMap.{w} R g) I (overMapUnitIso g).symm
  refine ⟨e.inv ≫ (freeHomEquiv _).symm fun i ↦ unitHomEquiv _ (c i), ?_⟩
  rw [Category.assoc, Iso.inv_comp_eq]
  refine (freeHomEquiv _).injective (funext fun i ↦ (unitHomEquiv _).symm.injective ?_)
  simp only [unitHomEquiv_symm_freeHomEquiv_apply]
  have hi : ιFree i ≫ (freeHomEquiv _).symm (fun i ↦ unitHomEquiv _ (c i)) = c i := by
    rw [← unitHomEquiv_symm_freeHomEquiv_apply]
    simp
  rw [← Category.assoc, hi, hc i, ← Category.assoc, ιFree_mapFreeIso_hom, Iso.symm_hom,
    Category.assoc, Functor.map_comp]

/-- **Tag 08FN.** Let `E` be a direct summand of a finite free module on `C/U`, and let `q : G ⟶ F`
be an epimorphism. A morphism `E ⟶ F` lifts to `G` on a covering of `U`. -/
@[stacks 08FN]
theorem exists_coveringSieve_lift {E F G : SheafOfModules.{w} (R.over U)}
    (hE : IsDirectSummandOfFiniteFree (R.over U) E) (q : G ⟶ F) [Epi q] (e : E ⟶ F) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ c : (overMap.{w} R g).obj E ⟶ (overMap.{w} R g).obj G,
        c ≫ (overMap.{w} R g).map q = (overMap.{w} R g).map e := by
  obtain ⟨n, j, r, hjr⟩ := (isDirectSummandOfFiniteFree_iff_free _ E).1 hE
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_lift_free q (r ≫ e)
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨c, hc⟩ := h g hg
  exact ⟨(overMap.{w} R g).map j ≫ c, by
    rw [Category.assoc, hc, ← Functor.map_comp, reassoc_of% hjr]⟩

/-! ### Complexes -/

variable {E F G : CochainComplex (SheafOfModules.{w} (R.over U)) ℤ}

/-- The restriction of complexes along a morphism of the site. -/
local notation:max g "^⋆" => Functor.mapHomologicalComplex (overMap R g) (ComplexShape.up ℤ)

/-- Let `α : E ⟶ F` be a morphism of complexes on `C/U` with `α^i = 0` for `i > n`. Let `E^n` be a
direct summand of a finite free module, and let `F` be exact in the degree `n`. On a covering of `U`
the morphism `α` is homotopic to one that vanishes in the degrees `≥ n`. -/
theorem exists_coveringSieve_homotopy_of_exactAt (α : E ⟶ F) (n : ℤ) (hα : ∀ i, n < i → α.f i = 0)
    (hE : IsDirectSummandOfFiniteFree (R.over U) (E.X n)) (hF : F.ExactAt n) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ β : g^⋆.obj E ⟶ g^⋆.obj F, Nonempty (Homotopy (g^⋆.map α) β) ∧ ∀ i, n ≤ i → β.f i = 0 := by
  obtain ⟨Z, q, i, e, hq, hqi, hei⟩ :=
    CochainComplex.exists_epi_of_exactAt α n hF (hα _ (by lia))
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_lift hE q e
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨c, hc⟩ := h g hg
  refine CochainComplex.exists_homotopy_of_lift (g^⋆.map α) n (fun i hi ↦ ?_) c ?_
  · rw [Functor.mapHomologicalComplex_map_f, hα i hi, Functor.map_zero]
  · rw [Functor.mapHomologicalComplex_obj_d, Functor.mapHomologicalComplex_map_f, ← hqi, ← hei,
      Functor.map_comp, Functor.map_comp, reassoc_of% hc]

/-- If the restriction of `α` along `g`, and then along `f`, is null-homotopic, so is that along
`f ≫ g`. -/
noncomputable def homotopyOverMapComp {V W : C} (g : V ⟶ U) (f : W ⟶ V) (α : E ⟶ F)
    (h : Homotopy (f^⋆.map (g^⋆.map α)) 0) : Homotopy ((f ≫ g)^⋆.map α) 0 :=
  let e : g^⋆ ⋙ f^⋆ ≅ (f ≫ g)^⋆ :=
    NatIso.mapHomologicalComplex (DCAG.SheafOfModules.overMapCompIso R g f) (ComplexShape.up ℤ)
  (Homotopy.ofEq (NatIso.naturality_1 e α).symm).trans
    (((h.compRight (e.hom.app F)).compLeft (e.inv.app E)).trans (Homotopy.ofEq (by simp)))

/-- **Tag 08FP, part (2).** Let `E` be strictly perfect with `E^i = 0` for `i < a`, and let `F` be
exact in the degrees `≥ a`. A morphism `E ⟶ F` is null-homotopic on a covering of `U`. -/
@[stacks 08FP "(2)"]
theorem exists_coveringSieve_homotopy_zero (hE : IsStrictlyPerfect (R.over U) E) (a : ℤ)
    (hEa : ∀ i < a, IsZero (E.X i)) (hF : ∀ i, a ≤ i → F.ExactAt i) (α : E ⟶ F) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g → Nonempty (Homotopy (g^⋆.map α) 0) := by
  obtain ⟨a', b, hb⟩ := hE.exists_isZero_X
  have hα : ∀ i, a + ((b + 1 - a).toNat : ℤ) ≤ i → α.f i = 0 := fun i hi ↦
    (hb i (Or.inr (by lia))).eq_of_src _ _
  clear hb
  generalize (b + 1 - a).toNat = k at hα
  induction k generalizing U with
  | zero =>
    refine ⟨⊤, J.top_mem U, fun V g _ ↦ ⟨Homotopy.ofEq ?_⟩⟩
    rw [show α = 0 from ?_, Functor.map_zero]
    ext1 i
    obtain hi | hi := lt_or_ge i a
    exacts [(hEa i hi).eq_of_src _ _, hα i (by simpa using hi)]
  | succ k ih =>
    obtain ⟨S, hS, h⟩ := exists_coveringSieve_homotopy_of_exactAt α (a + k)
      (fun i hi ↦ hα i (by push_cast; lia)) (hE.termDirectSummand _) (hF _ (by lia))
    refine J.exists_mem_of_locally hS _ fun V g hg ↦ ?_
    obtain ⟨β, ⟨H⟩, hβ⟩ := h g hg
    have := overMap_preservesFiniteLimits (R := R) g
    have := overMap_preservesFiniteColimits (R := R) g
    obtain ⟨T, hT, h'⟩ := ih (F := g^⋆.obj F)
      (isStrictlyPerfect_map (overMap.{w} R g) (overMapUnitIso g) hE)
      (fun i hi ↦ Functor.map_isZero (overMap.{w} R g) (hEa i hi))
      (fun i hi ↦ (hF i hi).map (overMap.{w} R g)) β hβ
    exact ⟨T, hT, fun W f hf ↦ (h' f hf).map fun H' ↦
      homotopyOverMapComp g f α (((overMap.{w} R f).mapHomotopy H).trans H')⟩

/-- **Tag 08FP, part (1).** A morphism from a strictly perfect complex to an acyclic complex is
null-homotopic on a covering of `U`. -/
@[stacks 08FP "(1)"]
theorem exists_coveringSieve_homotopy_zero_of_acyclic (hE : IsStrictlyPerfect (R.over U) E)
    (hF : F.Acyclic) (α : E ⟶ F) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g → Nonempty (Homotopy (g^⋆.map α) 0) :=
  have ⟨a, _, h⟩ := hE.exists_isZero_X
  exists_coveringSieve_homotopy_zero hE a (fun i hi ↦ h i (Or.inl hi)) (fun i _ ↦ hF i) α

/-- **Tag 08FQ.** Let `E` be strictly perfect with `E^i = 0` for `i < a`. Let `f : G ⟶ F` be an
isomorphism on the cohomology in the degrees `> a` and surjective on `H^a`. On a covering of `U`, a
morphism `E ⟶ F` lifts to `G` up to homotopy. -/
@[stacks 08FQ]
theorem exists_coveringSieve_lift_homotopy (hE : IsStrictlyPerfect (R.over U) E) (a : ℤ)
    (hEa : ∀ i < a, IsZero (E.X i)) (f : G ⟶ F) (hf : CochainComplex.IsApproximation f a)
    (α : E ⟶ F) : ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ β : g^⋆.obj E ⟶ g^⋆.obj G, Nonempty (Homotopy (β ≫ g^⋆.map f) (g^⋆.map α)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{w} (R.over U))
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_homotopy_zero hE a hEa
    (F := CochainComplex.mappingCone f) (fun i hi ↦
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (CochainComplex.isZero_homology_mappingCone_of_approximation f a hf.1 hf.2 i hi))
    (α ≫ CochainComplex.mappingCone.inr f)
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨H⟩ := h g hg
  refine CochainComplex.exists_lift_of_homotopy_inr _ _ ((Homotopy.ofEq ?_).trans
    ((H.compRight (CochainComplex.mappingCone.mapHomologicalComplexIso f _).hom).trans
      (Homotopy.ofEq zero_comp)))
  rw [Functor.map_comp, Category.assoc, CochainComplex.mappingCone.map_inr]

/-- **Tag 08FR, part (2).** A morphism of complexes `α : E ⟶ F` with `E` strictly perfect that is
zero in the derived category is null-homotopic on a covering of `U`. -/
@[stacks 08FR "local_null_homotopy, along an arrow of the site"]
theorem exists_coveringSieve_homotopy_zero_of_Q_map_eq_zero
    [HasDerivedCategory.{d} (SheafOfModules.{w} (R.over U))] (hE : IsStrictlyPerfect (R.over U) E)
    (α : E ⟶ F) (hα : DerivedCategory.Q.map α = 0) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g → Nonempty (Homotopy (g^⋆.map α) 0) := by
  obtain ⟨K, β, j, hK, ⟨H⟩⟩ := CochainComplex.exists_acyclic_of_Q_map_eq_zero α hα
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_homotopy_zero_of_acyclic hE hK β
  refine ⟨S, hS, fun V g hg ↦ (h g hg).map fun H' ↦ ?_⟩
  exact ((overMap.{w} R g).mapHomotopy H).trans ((Homotopy.ofEq (Functor.map_comp _ _ _)).trans
    ((H'.compRight (g^⋆.map j)).trans (Homotopy.ofEq zero_comp)))

section Derived

variable [hD : ∀ V : C, HasDerivedCategory.{d'} (SheafOfModules.{w} (R.over V))]
  [HasDerivedCategory.{d} (SheafOfModules.{w} (R.over U))]

attribute [local instance] overMap_preservesFiniteLimits overMap_preservesFiniteColimits

/-- **Tag 08FR, part (1).** Let `E` and `F` be complexes on `C/U` with `E` strictly perfect. On a
covering of `U`, a morphism `E ⟶ F` of the derived category is given by a morphism of complexes. -/
@[stacks 08FR "local_representation"]
theorem exists_coveringSieve_Q_map (hE : IsStrictlyPerfect (R.over U) E)
    (α : DerivedCategory.Q.obj E ⟶ DerivedCategory.Q.obj F) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g → ∃ β : g^⋆.obj E ⟶ g^⋆.obj F,
      (overMap.{w} R g).mapDerivedCategory.map α ≫
          (overMap.{w} R g).mapDerivedCategoryFactors.hom.app F =
        (overMap.{w} R g).mapDerivedCategoryFactors.hom.app E ≫ DerivedCategory.Q.map β := by
  obtain ⟨a, _, ha⟩ := hE.exists_isZero_X
  obtain ⟨K, γ, s, hs, hα⟩ := DerivedCategory.left_fac α
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hs
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_lift_homotopy hE a (fun i hi ↦ ha i (Or.inl hi)) s
    (CochainComplex.isApproximation_of_quasiIso s a) γ
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨β, ⟨H⟩⟩ := h g hg
  exact ⟨β, Functor.mapDerivedCategory_map_eq_of_Q_eq _ α γ s hs hα β
    (DerivedCategory.Q_map_eq_of_homotopy _ H)⟩

/-- If `E ≅ F` in the derived category and `E` is strictly perfect, then on a covering of `U`
there are quasi-isomorphisms from the restrictions of `E` to those of `F`. -/
theorem exists_coveringSieve_quasiIso (hE : IsStrictlyPerfect (R.over U) E)
    (e : DerivedCategory.Q.obj E ≅ DerivedCategory.Q.obj F) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (g : V ⟶ U), S g →
      ∃ β : g^⋆.obj E ⟶ g^⋆.obj F, QuasiIso β := by
  obtain ⟨S, hS, h⟩ := exists_coveringSieve_Q_map hE e.hom
  refine ⟨S, hS, fun V g hg ↦ (h g hg).imp fun β hβ ↦ ?_⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso (C := SheafOfModules.{w} (R.over V)),
    ← isIso_comp_left_iff ((overMap.{w} R g).mapDerivedCategoryFactors.hom.app E), ← hβ]
  infer_instance

end Derived

end SheafOfModules

end
