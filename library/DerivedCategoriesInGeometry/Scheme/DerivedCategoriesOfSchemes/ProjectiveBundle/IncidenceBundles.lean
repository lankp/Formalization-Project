/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.IncidenceHypersurface
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.ProjectiveLineBundleDimension
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.AlgebraicCurves.InseparableGenusChangeCurveDimension
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.IncidenceProjectiveBundle
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.RegularSchemes

/-!
# The incidence hypersurface of two projective line bundles

Let $\theta \colon F \to E$ be a morphism of modules of rank two on a regular integral scheme $X$ of
finite type over a field. Let $A = \mathbf{P}(F^\vee)$ and $B = \mathbf{P}(E)$, and let
$Z_1 \subset A$ and $Z_2 \subset B$ be the zero loci of the two sections given by $\theta$. If
$Z_1$, $Z_2$ and $W = Z_1 \times_X Z_2$ have dimension $\dim X - 1$, then the inverse images
$D_1$ and $D_2$ of $Z_1$ and $Z_2$ are Tor-independent Cartier divisors in the hypersurface
$H \subset A \times_X B$, and $H$ is $A$ and $B$ outside $Z_1$ and $Z_2$.

## Main results

* `DCAG.Duality.isIso_incidence_left`, `DCAG.Duality.isIso_incidence_right`: $H$ is $A$ outside
  $Z_1$ and $B$ outside $Z_2$.
* `DCAG.Duality.hasRegularCodimension_inverseImage_left`,
  `DCAG.Duality.hasRegularCodimension_inverseImage_right`: the sections are regular.
* `DCAG.Duality.exists_incidenceHypersurface_projectiveBundle`: the hypersurface.

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory DCAG.Divisors
open AlgebraicGeometry.Scheme.Modules
open DCAG.FundamentalGroup (pullbackDualSheafIso)
open DCAG.AlgebraicGeometry.ReflexiveModules DCAG.RelativeProj

universe u

namespace AlgebraicGeometry

/-- The zero locus of a morphism does not change by composition with an isomorphism. -/
theorem IsZeroLocus.of_isIso_comp {X V : Scheme.{u}} {N N' L : X.Modules} {τ : N ⟶ L} {i : V ⟶ X}
    (h : IsZeroLocus τ i) (e : N' ⟶ N) [IsIso e] {τ' : N' ⟶ L} (h' : τ' = e ≫ τ) :
    IsZeroLocus τ' i :=
  h.congr fun f ↦ by rw [h', Functor.map_comp, Preadditive.IsIso.comp_left_eq_zero]

end AlgebraicGeometry

namespace DCAG.Duality

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable {X A B Z₁ Z₂ W : Scheme.{u}} {q₁ : A ⟶ X} {q₂ : B ⟶ X} {i₁ : Z₁ ⟶ A} {i₂ : Z₂ ⟶ B}
  {p₁ : W ⟶ Z₁} {p₂ : W ⟶ Z₂}

/-- The fibre product of $Z_1$ and $Z_2$ over $X$ is the intersection of their inverse images in
$A \times_X B$. -/
theorem exists_isPullback_inverseImages {P D₁ D₂ : Scheme.{u}} {pr₁ : P ⟶ A} {pr₂ : P ⟶ B}
    (sq : IsPullback pr₁ pr₂ q₁ q₂) {κ₁ : D₁ ⟶ P} {π₁ : D₁ ⟶ Z₁} (sq₁ : IsPullback κ₁ π₁ pr₁ i₁)
    {κ₂ : D₂ ⟶ P} {π₂ : D₂ ⟶ Z₂} (sq₂ : IsPullback κ₂ π₂ pr₂ i₂)
    (sqW : IsPullback p₁ p₂ (i₁ ≫ q₁) (i₂ ≫ q₂)) :
    ∃ (a₁ : W ⟶ D₁) (a₂ : W ⟶ D₂), IsPullback a₁ a₂ κ₁ κ₂ ∧ a₁ ≫ π₁ = p₁ ∧ a₂ ≫ π₂ = p₂ := by
  let w : W ⟶ P := sq.lift (p₁ ≫ i₁) (p₂ ≫ i₂) (by simpa using sqW.w)
  let a₁ := sq₁.lift w p₁ (sq.lift_fst _ _ _)
  let a₂ := sq₂.lift w p₂ (sq.lift_snd _ _ _)
  have e₁ : a₁ ≫ π₁ = p₁ := sq₁.lift_snd _ _ _
  have e₂ : a₂ ≫ π₂ = p₂ := sq₂.lift_snd _ _ _
  have e₁' : a₁ ≫ κ₁ = w := sq₁.lift_fst _ _ _
  have e₂' : a₂ ≫ κ₂ = w := sq₂.lift_fst _ _ _
  refine ⟨a₁, a₂, ⟨⟨e₁'.trans e₂'.symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ sqW.lift
    (s.fst ≫ π₁) (s.snd ≫ π₂) ?_) (fun s ↦ ?_) (fun s ↦ ?_) fun s m h h' ↦ ?_⟩⟩, e₁, e₂⟩
  · simp only [Category.assoc, ← sq₁.w_assoc, ← sq₂.w_assoc, ← sq.w, reassoc_of% s.condition]
  · refine sq₁.hom_ext ?_ ?_
    · rw [Category.assoc, e₁']
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, sqW.lift_fst_assoc, Category.assoc, Category.assoc, sq₁.w]
      · rw [Category.assoc, sq.lift_snd, sqW.lift_snd_assoc, Category.assoc, s.condition,
          Category.assoc, sq₂.w]
    · rw [Category.assoc, e₁, sqW.lift_fst]
  · refine sq₂.hom_ext ?_ ?_
    · rw [Category.assoc, e₂']
      refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, sqW.lift_fst_assoc, Category.assoc, ← s.condition,
          Category.assoc, sq₁.w]
      · rw [Category.assoc, sq.lift_snd, sqW.lift_snd_assoc, Category.assoc, Category.assoc, sq₂.w]
    · rw [Category.assoc, e₂, sqW.lift_snd]
  · refine sqW.hom_ext ?_ ?_
    · rw [sqW.lift_fst, ← h, Category.assoc, e₁]
    · rw [sqW.lift_snd, ← h', Category.assoc, e₂]

/-- The determinant of a module of rank two on a composition of pullbacks. -/
theorem nonempty_exteriorPower_pullback_iso {P H : Scheme.{u}} {ϖ : P ⟶ X} {ι : H ⟶ P} {g : H ⟶ A}
    (w : g ≫ q₁ = ι ≫ ϖ) (M : X.Modules) {N : P.Modules}
    (e : N ≅ (Scheme.Modules.pullback ϖ).obj M) :
    Nonempty (exteriorPower ((Scheme.Modules.pullback ι).obj N) 2 ≅
      (Scheme.Modules.pullback g).obj (exteriorPower ((Scheme.Modules.pullback q₁).obj M) 2)) :=
  ⟨(exteriorPowerFunctor H 2).mapIso ((Scheme.Modules.pullback ι).mapIso e ≪≫
    (Scheme.Modules.pullbackComp ι ϖ).app M ≪≫ (Scheme.Modules.pullbackCongr w).symm.app M ≪≫
      (Scheme.Modules.pullbackComp g q₁).symm.app M) ≪≫ (exteriorPowerPullbackIso g _ 2).symm⟩

/-- The projective bundle of a module of rank two, with its tautological quotient. -/
theorem isProjectiveLineBundle_projectiveBundle {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 2) :
    IsProjectiveLineBundle (projectiveBundleToBase X M) (tautologicalDatumTwist M) :=
  ⟨M, inferInstance, (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).2 hM, Iso.refl _,
    Category.id_comp _, ⟨((Scheme.Modules.pullbackId _).app _).symm⟩⟩

section Main

variable {X Z₁ Z₂ W : Scheme.{u}} {F E : X.Modules} [E.IsQuasicoherent]
  [(dualSheaf F).IsQuasicoherent] {θ : F ⟶ E}
  (hF : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F 2)
  (hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 2)
  {i₁ : Z₁ ⟶ projectiveBundle X (dualSheaf F)} {i₂ : Z₂ ⟶ projectiveBundle X E}
  [IsClosedImmersion i₁] [IsClosedImmersion i₂]
  (z₁ : IsZeroLocus ((Scheme.Modules.pullback (projectiveBundleToBase X (dualSheaf F))).map
    (dualMap θ) ≫ tautologicalDatumUniv (dualSheaf F)) i₁)
  (z₂ : IsZeroLocus ((Scheme.Modules.pullback (projectiveBundleToBase X E)).map θ ≫
    tautologicalDatumUniv E) i₂)
  {P : Scheme.{u}} {pr₁ : P ⟶ projectiveBundle X (dualSheaf F)} {pr₂ : P ⟶ projectiveBundle X E}
  (sq : IsPullback pr₁ pr₂ (projectiveBundleToBase X (dualSheaf F)) (projectiveBundleToBase X E))

omit [IsClosedImmersion i₁] in
include hE z₁ in
/-- The inverse image of $Z_1$ as a zero locus. -/
theorem isZeroLocus_inverseImage_left {D₁ : Scheme.{u}} {κ₁ : D₁ ⟶ P} {π₁ : D₁ ⟶ Z₁}
    (sq₁ : IsPullback κ₁ π₁ pr₁ i₁) : IsZeroLocus (dualMap (pullbackMorphism θ sq.w) ≫
      pullbackDualQuotient hF.isFiniteLocallyFree pr₁
        (tautologicalDatumUniv (dualSheaf F))) κ₁ := by
  have : IsIso (dualMap (pullbackSquareIso sq.w E).hom) :=
    ⟨dualMap (pullbackSquareIso sq.w E).inv, by simp [← dualMap_comp], by simp [← dualMap_comp]⟩
  exact IsZeroLocus.of_isIso_comp (z₁.of_isPullback sq₁.flip) _
    (dualMap_pullbackMorphism_comp hF.isFiniteLocallyFree hE.isFiniteLocallyFree θ sq.w _)

omit [IsClosedImmersion i₂] in
include z₂ in
/-- The inverse image of $Z_2$ as a zero locus. -/
theorem isZeroLocus_inverseImage_right {D₂ : Scheme.{u}} {κ₂ : D₂ ⟶ P} {π₂ : D₂ ⟶ Z₂}
    (sq₂ : IsPullback κ₂ π₂ pr₂ i₂) : IsZeroLocus (pullbackMorphism θ sq.w ≫
      (Scheme.Modules.pullback pr₂).map (tautologicalDatumUniv E)) κ₂ :=
  IsZeroLocus.of_isIso_comp (z₂.of_isPullback sq₂.flip) _ (pullbackMorphism_comp_map θ sq.w _)

include hF sq in
/-- The determinants of the modules on $A \times_X B$, restricted to a subscheme $H$. -/
theorem nonempty_exteriorPower_incidence {H : Scheme.{u}} (ι : H ⟶ P) :
    Nonempty (exteriorPower ((Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback pr₂).obj
      ((Scheme.Modules.pullback (projectiveBundleToBase X E)).obj E))) 2 ≅
        (Scheme.Modules.pullback (ι ≫ pr₁)).obj (exteriorPower ((Scheme.Modules.pullback
          (projectiveBundleToBase X (dualSheaf F))).obj E) 2)) ∧
    Nonempty (exteriorPower ((Scheme.Modules.pullback ι).obj (dualSheaf
      ((Scheme.Modules.pullback pr₁).obj ((Scheme.Modules.pullback
        (projectiveBundleToBase X (dualSheaf F))).obj F)))) 2 ≅
        (Scheme.Modules.pullback (ι ≫ pr₂)).obj (exteriorPower ((Scheme.Modules.pullback
          (projectiveBundleToBase X E)).obj (dualSheaf F)) 2)) := by
  have fF := hF.isFiniteLocallyFree
  have hA := isFiniteLocallyFree_pullback_obj (projectiveBundleToBase X (dualSheaf F)) F fF
  exact ⟨nonempty_exteriorPower_pullback_iso (g := ι ≫ pr₁) (Category.assoc _ _ _) E
      ((pullbackSquareIso sq.w E).symm ≪≫ (Scheme.Modules.pullbackComp _ _).app E),
    nonempty_exteriorPower_pullback_iso (g := ι ≫ pr₂) (Category.assoc _ _ _) (dualSheaf F)
      ((pullbackDualSheafIso pr₁ _ hA).symm ≪≫
        (Scheme.Modules.pullback pr₁).mapIso (pullbackDualSheafIso _ F fF).symm ≪≫
          pullbackSquareIso sq.w (dualSheaf F) ≪≫ (Scheme.Modules.pullbackComp _ _).app _)⟩

section Bundles

variable [IsIso (toDoubleDual
    ((Scheme.Modules.pullback pr₁).obj ((Scheme.Modules.pullback
      (projectiveBundleToBase X (dualSheaf F))).obj F)))]
  {H : Scheme.{u}} {ι : H ⟶ P} [Mono ι]
  (z : IsZeroLocus (incidencePairing hF.isFiniteLocallyFree θ sq.w
    (tautologicalDatumUniv (dualSheaf F)) (tautologicalDatumUniv E)) ι)

include hE z₁ z in
/-- **The hypersurface over the first side** ([JL22, Theorem 3.1]): $H$ is the projective bundle of
a cokernel on $A$, and it is $A$ outside $Z_1$. -/
theorem isIso_incidence_left (U : (projectiveBundle X (dualSheaf F)).Opens)
    (hU : Disjoint (U : Set (projectiveBundle X (dualSheaf F))) (Set.range i₁)) :
    IsIso ((ι ≫ pr₁) ∣_ U) := by
  have fF := hF.isFiniteLocallyFree
  have b := isProjectiveLineBundle_projectiveBundle (dualSheaf F)
    (isFiniteLocallyFreeOfRank_dualSheaf F 2 hF)
  have hA := isFiniteLocallyFree_pullback_obj (projectiveBundleToBase X (dualSheaf F)) F fF
  have := isIso_toDoubleDual_of_isFiniteLocallyFree ((Scheme.Modules.pullback
      (projectiveBundleToBase X (dualSheaf F))).obj F)
  have i₁' := b.isInvertible
  have hL := DCAG.Divisors.isFiniteLocallyFree_of_isInvertible _
    (tautologicalDatumTwist (dualSheaf F))
  refine isIso_morphismRestrict_leftSection fF hE θ i₁' z₁ sq ?_ U hU
  rw [pullbackPairing_leftSection fF θ hL]
  rw [incidencePairing_eq] at z
  exact IsZeroLocus.of_isIso_comp z (pullbackDualSheafIso pr₁ _ hL).hom rfl

include hE z₂ z in
/-- **The hypersurface over the second side** ([JL22, Theorem 3.1]): $H$ is the projective bundle of
a cokernel on $B$, and it is $B$ outside $Z_2$. -/
theorem isIso_incidence_right (U : (projectiveBundle X E).Opens)
    (hU : Disjoint (U : Set (projectiveBundle X E)) (Set.range i₂)) :
    IsIso ((ι ≫ pr₂) ∣_ U) := by
  have fF := hF.isFiniteLocallyFree
  have hF' := isFiniteLocallyFreeOfRank_dualSheaf F 2 hF
  have i₁' := (isProjectiveLineBundle_projectiveBundle (dualSheaf F) hF').isInvertible
  have i₂' := (isProjectiveLineBundle_projectiveBundle E hE).isInvertible
  have h₁ := DCAG.Divisors.isFiniteLocallyFree_of_isInvertible _
    (tautologicalDatumTwist (dualSheaf F))
  have h₂ := DCAG.Divisors.isFiniteLocallyFree_of_isInvertible _ (tautologicalDatumTwist E)
  rw [incidencePairing_eq] at z
  have z' : IsZeroLocus (dualMap (pullbackMorphism θ sq.w ≫ (Scheme.Modules.pullback pr₂).map
      (tautologicalDatumUniv E)) ≫ pullbackDualQuotient fF pr₁
        (tautologicalDatumUniv (dualSheaf F))) ι :=
    z.congr fun g ↦ (pullback_map_dualQuotient_comp_eq_zero_iff
      (isFiniteLocallyFree_pullback_obj pr₂ _ h₂)
      (isFiniteLocallyFree_pullback_obj pr₁ _ h₁) _ _ g).symm
  refine isIso_morphismRestrict_rightSection fF hF' θ i₂' z₂ sq.flip ?_ U hU
  rw [pullbackPairing_rightSection fF θ h₂ sq.w]
  exact IsZeroLocus.of_isIso_comp z' (pullbackDualSheafIso pr₂ _ h₂).hom rfl

end Bundles

section Dimension

variable {k : Type u} [Field k] [IsNoetherian X] [IsIntegral X] (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f] (hX : IsRegular X)

include hF hE z₁ sq hX f in
/-- **The inverse image of $Z_1$ in $A \times_X B$ is given by a regular section**, if $Z_1$ has
codimension two in $A$. -/
theorem hasRegularCodimension_inverseImage_left
    (d₁ : topologicalKrullDim Z₁ + 1 = topologicalKrullDim X) {D₁ : Scheme.{u}} {κ₁ : D₁ ⟶ P}
    [IsClosedImmersion κ₁] {π₁ : D₁ ⟶ Z₁} (sq₁ : IsPullback κ₁ π₁ pr₁ i₁) :
    HasRegularCodimension κ₁ 2 := by
  have h₁ := isProjectiveLineBundle_projectiveBundle (dualSheaf F)
    (isFiniteLocallyFreeOfRank_dualSheaf F 2 hF)
  have h₂ := isProjectiveLineBundle_projectiveBundle E hE
  have := h₁.smooth
  have := h₁.isIntegral
  have : Smooth pr₁ := (h₂.of_isPullback sq.flip).smooth
  have := isFiniteLocallyFree_pullback_obj (projectiveBundleToBase X (dualSheaf F)) F
    hF.isFiniteLocallyFree
  have := isIso_toDoubleDual_of_isFiniteLocallyFree ((Scheme.Modules.pullback
    (projectiveBundleToBase X (dualSheaf F))).obj F)
  refine (hasRegularCodimension_leftSection hF.isFiniteLocallyFree hE θ h₁.isInvertible z₁
    (projectiveBundleToBase X (dualSheaf F) ≫ f) (AlgebraicGeometry.isCohenMacaulay_of_isRegular
      (isRegular_of_smooth (projectiveBundleToBase X (dualSheaf F)) inferInstance hX))
        ?_).of_isPullback sq₁.flip
  rw [h₁.topologicalKrullDim_eq, ← d₁, add_assoc, one_add_one_eq_two]

include hF hE z₂ sq hX f in
/-- **The inverse image of $Z_2$ in $A \times_X B$ is given by a regular section**, if $Z_2$ has
codimension two in $B$. -/
theorem hasRegularCodimension_inverseImage_right
    (d₂ : topologicalKrullDim Z₂ + 1 = topologicalKrullDim X) {D₂ : Scheme.{u}} {κ₂ : D₂ ⟶ P}
    [IsClosedImmersion κ₂] {π₂ : D₂ ⟶ Z₂} (sq₂ : IsPullback κ₂ π₂ pr₂ i₂) :
    HasRegularCodimension κ₂ 2 := by
  have hF' := isFiniteLocallyFreeOfRank_dualSheaf F 2 hF
  have h₁ := isProjectiveLineBundle_projectiveBundle (dualSheaf F) hF'
  have h₂ := isProjectiveLineBundle_projectiveBundle E hE
  have := h₂.smooth
  have := h₂.isIntegral
  have : Smooth pr₂ := (h₁.of_isPullback sq).smooth
  refine (hasRegularCodimension_rightSection hF.isFiniteLocallyFree hF' θ h₂.isInvertible z₂
    (projectiveBundleToBase X E ≫ f) (AlgebraicGeometry.isCohenMacaulay_of_isRegular
      (isRegular_of_smooth (projectiveBundleToBase X E) inferInstance hX))
        ?_).of_isPullback sq₂.flip
  rw [h₂.topologicalKrullDim_eq, ← d₂, add_assoc, one_add_one_eq_two]

/-- A scheme with the dimension of a non-empty scheme is non-empty. -/
private lemma nonempty_of_topologicalKrullDim_eq {D X : Scheme.{u}} [Nonempty X]
    (h : topologicalKrullDim D = topologicalKrullDim X) : Nonempty D := by
  rwa [← not_isEmpty_iff, ← topologicalKrullDim_eq_bot_iff_isEmpty, h,
    topologicalKrullDim_eq_bot_iff_isEmpty, not_isEmpty_iff]

/-- A projective line bundle over a regular scheme is regular. -/
private lemma IsProjectiveLineBundle.isRegular {X A : Scheme.{u}} {q : A ⟶ X} {L : A.Modules}
    (h : IsProjectiveLineBundle q L) (hX : IsRegular X) : IsRegular A :=
  isRegular_of_smooth q h.smooth hX

/-- A projective line bundle over an integral locally Noetherian scheme is smooth over it, integral
and locally Noetherian. -/
private lemma IsProjectiveLineBundle.smooth_and_isIntegral_and_isLocallyNoetherian
    {X A : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X] {q : A ⟶ X} {L : A.Modules}
    (h : IsProjectiveLineBundle q L) : Smooth q ∧ IsIntegral A ∧ IsLocallyNoetherian A :=
  have := h.smooth
  ⟨h.smooth, h.isIntegral, LocallyOfFiniteType.isLocallyNoetherian q⟩

/-- A projective line bundle over a projective line bundle over $X$ has dimension $\dim X + 2$. -/
private lemma IsProjectiveLineBundle.topologicalKrullDim_add_three_le {W X A P : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian A]
    {q : A ⟶ X} {L : A.Modules} {p : P ⟶ A} {M : P.Modules} (h' : IsProjectiveLineBundle p M)
    (h : IsProjectiveLineBundle q L) (d : topologicalKrullDim W + 1 = topologicalKrullDim X) :
    topologicalKrullDim W + 3 ≤ topologicalKrullDim P := by
  rw [h'.topologicalKrullDim_eq, h.topologicalKrullDim_eq, ← d, add_assoc, add_assoc,
    one_add_one_eq_two, add_comm (1 : WithBot ℕ∞), two_add_one_eq_three]

/-- A finite locally free module of rank two is reflexive. -/
private lemma isIso_toDoubleDual_of_isFiniteLocallyFreeOfRank {P : Scheme.{u}} {M : P.Modules}
    (hM : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 2) : IsIso (toDoubleDual M) :=
  have := hM.isFiniteLocallyFree
  isIso_toDoubleDual_of_isFiniteLocallyFree M

/-- An isomorphism between tensor products with pullbacks along `ι` of pullbacks along `p` and `p'`,
written with the pullbacks along `ι ≫ p` and `ι ≫ p'`. -/
private def tensorPullbackCompIso {H P A B : Scheme.{u}} (ι : H ⟶ P) (p : P ⟶ A) (p' : P ⟶ B)
    {M : A.Modules} {N : B.Modules} {Δ Λ Λ' : H.Modules}
    (m : Δ ⊗ (Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback p).obj M) ≅
      (Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback p').obj N) ⊗ Λ) (w : Λ ≅ Λ') :
    Δ ⊗ (Scheme.Modules.pullback (ι ≫ p)).obj M ≅
      (Scheme.Modules.pullback (ι ≫ p')).obj N ⊗ Λ' :=
  whiskerLeftIso _ ((Scheme.Modules.pullbackComp ι p).app M).symm ≪≫ m ≪≫
    ((Scheme.Modules.pullbackComp ι p').app N ⊗ᵢ w)

include hF hE z₁ z₂ sq f hX in
/-- **The incidence hypersurface of two projective line bundles** ([JL22, Theorem 3.1]). The inverse
images $D_1$ and $D_2$ of $Z_1$ and $Z_2$ are Tor-independent Cartier divisors in the hypersurface
$H \subset A \times_X B$ of class $\mathcal{O}(1, 1)$, their classes are
$\mathcal{O}(1, -1) \otimes \Lambda^2 E$ and $\mathcal{O}(-1, 1) \otimes \Lambda^2 F^\vee$, and $H$
is $A$ and $B$ outside $Z_1$ and $Z_2$. -/
theorem exists_incidenceHypersurface_projectiveBundle
    (d₁ : topologicalKrullDim Z₁ + 1 = topologicalKrullDim X)
    (d₂ : topologicalKrullDim Z₂ + 1 = topologicalKrullDim X)
    (d : topologicalKrullDim W + 1 = topologicalKrullDim X) {D₁ D₂ : Scheme.{u}} {κ₁ : D₁ ⟶ P}
    [IsClosedImmersion κ₁] {κ₂ : D₂ ⟶ P} [IsClosedImmersion κ₂] {π₁ : D₁ ⟶ Z₁} {π₂ : D₂ ⟶ Z₂}
    (sq₁ : IsPullback κ₁ π₁ pr₁ i₁) (sq₂ : IsPullback κ₂ π₂ pr₂ i₂) {a₁ : W ⟶ D₁} {a₂ : W ⟶ D₂}
    (sqD : IsPullback a₁ a₂ κ₁ κ₂) :
    ∃ (H : Scheme.{u}) (ι : H ⟶ P) (_ : IsClosedImmersion ι) (j₁ : D₁ ⟶ H) (j₂ : D₂ ⟶ H)
      (_ : IsClosedImmersion j₁) (_ : IsClosedImmersion j₂)
      (_ : IsEffectiveCartierDivisor ι.ker) (_ : IsEffectiveCartierDivisor j₁.ker)
      (_ : IsEffectiveCartierDivisor j₂.ker), j₁ ≫ ι = κ₁ ∧ j₂ ≫ ι = κ₂ ∧
      IsPullback a₁ a₂ j₁ j₂ ∧ TorIndependent j₂ j₁ ∧
      (∀ U : (projectiveBundle X (dualSheaf F)).Opens,
        Disjoint (U : Set (projectiveBundle X (dualSheaf F))) (Set.range i₁) →
          IsIso ((ι ≫ pr₁) ∣_ U)) ∧
      (∀ U : (projectiveBundle X E).Opens,
        Disjoint (U : Set (projectiveBundle X E)) (Set.range i₂) → IsIso ((ι ≫ pr₂) ∣_ U)) ∧
      Nonempty (divisorSheaf ι.ker ≅
        (Scheme.Modules.pullback pr₁).obj (tautologicalDatumTwist (dualSheaf F)) ⊗
          (Scheme.Modules.pullback pr₂).obj (tautologicalDatumTwist E)) ∧
      Nonempty (divisorSheaf j₁.ker ⊗
        (Scheme.Modules.pullback (ι ≫ pr₂)).obj (tautologicalDatumTwist E) ≅
          (Scheme.Modules.pullback (ι ≫ pr₁)).obj (tautologicalDatumTwist (dualSheaf F)) ⊗
            (Scheme.Modules.pullback (ι ≫ pr₁)).obj (exteriorPower ((Scheme.Modules.pullback
              (projectiveBundleToBase X (dualSheaf F))).obj E) 2)) ∧
      Nonempty (divisorSheaf j₂.ker ⊗
        (Scheme.Modules.pullback (ι ≫ pr₁)).obj (tautologicalDatumTwist (dualSheaf F)) ≅
          (Scheme.Modules.pullback (ι ≫ pr₂)).obj (tautologicalDatumTwist E) ⊗
            (Scheme.Modules.pullback (ι ≫ pr₂)).obj (exteriorPower ((Scheme.Modules.pullback
              (projectiveBundleToBase X E)).obj (dualSheaf F)) 2)) := by
  have hF' := isFiniteLocallyFreeOfRank_dualSheaf F 2 hF
  have h₁ := isProjectiveLineBundle_projectiveBundle (dualSheaf F) hF'
  have h₂ := isProjectiveLineBundle_projectiveBundle E hE
  have h₂' := h₂.of_isPullback sq.flip
  have h₁' := h₁.of_isPullback sq
  have hD₁ := h₂'.of_isPullback sq₁
  obtain ⟨_, _, _⟩ := h₁.smooth_and_isIntegral_and_isLocallyNoetherian
  obtain ⟨_, _, _⟩ := h₂'.smooth_and_isIntegral_and_isLocallyNoetherian
  have := LocallyOfFiniteType.isLocallyNoetherian i₁
  have : Nonempty D₁ := nonempty_of_topologicalKrullDim_eq (hD₁.topologicalKrullDim_eq.trans d₁)
  have hA := isFiniteLocallyFreeOfRank_pullback_obj pr₁ _ 2
    (isFiniteLocallyFreeOfRank_pullback_obj (projectiveBundleToBase X (dualSheaf F)) F 2 hF)
  have := isIso_toDoubleDual_of_isFiniteLocallyFreeOfRank hA
  obtain ⟨H, ι, h, j₁, j₂, c₁, c₂, e, e₁, e₂, hj₁, hj₂, z, sqW, hT, k₀, ⟨m₁⟩, ⟨m₂⟩⟩ :=
    exists_incidenceHypersurface (pr₁ ≫ projectiveBundleToBase X (dualSheaf F) ≫ f)
      (AlgebraicGeometry.isCohenMacaulay_of_isRegular (h₂'.isRegular (h₁.isRegular hX))) hA
      (isFiniteLocallyFreeOfRank_pullback_obj pr₂ _ 2
        (isFiniteLocallyFreeOfRank_pullback_obj _ E 2 hE))
      (isFiniteLocallyFreeOfRank_dualSheaf _ 2 hA) h₁'.isInvertible h₂'.isInvertible _ _ _
      (isZeroLocus_inverseImage_left hF hE z₁ sq sq₁) (isZeroLocus_inverseImage_right z₂ sq sq₂) sqD
      (hasRegularCodimension_inverseImage_left hF hE z₁ sq f hX d₁ sq₁)
      (hasRegularCodimension_inverseImage_right hF hE z₂ sq f hX d₂ sq₂)
      (h₂'.topologicalKrullDim_add_three_le h₁ d)
  rw [← incidencePairing_eq] at z
  obtain ⟨⟨w₁⟩, ⟨w₂⟩⟩ := nonempty_exteriorPower_incidence hF sq ι
  exact ⟨H, ι, h, j₁, j₂, c₁, c₂, e, e₁, e₂, hj₁, hj₂, sqW, hT, isIso_incidence_left hF hE z₁ sq z,
    isIso_incidence_right hF hE z₂ sq z, k₀,
    ⟨tensorPullbackCompIso ι pr₂ pr₁ m₁ w₁⟩, ⟨tensorPullbackCompIso ι pr₁ pr₂ m₂ w₂⟩⟩

end Dimension

end Main

end DCAG.Duality
