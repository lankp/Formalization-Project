/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DetectingBoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSetBaseChangeMate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SmallEtaleBaseChangeMate
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePerfectSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CompactHomVanishing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DetectingBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.KoszulTruncatedOrthogonality
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceUnitNaturality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Detecting boundedness above by perfect objects

Let `X` be a quasi-compact quasi-separated algebraic space and `E` in `D_QCoh(𝒪_X)`. If for every
perfect `P` the group `Hom(P[-i], E)` vanishes for large `i`, then `E` is bounded above. The proof
is an induction over elementary distinguished squares.

## Main definitions

* `CategoryTheory.Pretriangulated.highHomVanishing`: the objects `P` such that `Hom(P[-i], M) = 0`
  for large `i`.
* `AlgebraicGeometry.Space.HighHomVanishingOnCompact`: the condition on `E`.

## Main results

* `AlgebraicGeometry.Space.exists_isLE_of_highHomVanishingOnCompact`: the theorem.
* `AlgebraicGeometry.Space.highHomVanishingOnCompact_of_generator`: it is enough to have the
  vanishing for one perfect generator.

## References

* [Stacks Project, Tag 0GFH](https://stacks.math.columbia.edu/tag/0GFH)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects `P` such that `Hom(P[-i], M) = 0` for all large `i`. -/
def highHomVanishing (M : C) : ObjectProperty C :=
  fun P => ∃ N : ℤ, ∀ i : ℤ, N ≤ i → Subsingleton (P⟦-i⟧ ⟶ M)

variable (M : C)

/-- `highHomVanishing M` is stable under retracts. -/
instance : (highHomVanishing M).IsStableUnderRetracts where
  of_retract {X Y} r := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun i hi => ⟨fun f g => ?_⟩⟩
    have key : ∀ f : X⟦-i⟧ ⟶ M, f = (r.i⟦-i⟧') ≫ (r.r⟦-i⟧' ≫ f) := fun f => by
      rw [← Category.assoc, ← Functor.map_comp, r.retract, Functor.map_id, Category.id_comp]
    rw [key f, key g, (hN i hi).elim (r.r⟦-i⟧' ≫ f) (r.r⟦-i⟧' ≫ g)]

/-- `highHomVanishing M` is closed under isomorphisms. -/
instance : (highHomVanishing M).IsClosedUnderIsomorphisms where
  of_iso e h := (highHomVanishing M).prop_of_retract
    { i := e.inv, r := e.hom, retract := e.inv_hom_id } h

/-- `highHomVanishing M` contains a zero object. -/
instance : (highHomVanishing M).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
    exact ⟨Z, hZ, 0, fun i _ => ⟨fun f g => ((shiftFunctor C (-i)).map_isZero hZ).eq_of_src f g⟩⟩

/-- `highHomVanishing M` is stable under all shifts `[a]`, `a : ℤ`. -/
instance : (highHomVanishing M).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun P => by
    rintro ⟨N, hN⟩
    refine ⟨N + a, fun i hi => ?_⟩
    have e := (shiftFunctorAdd' C a (-i) (-(i - a)) (by lia)).app P
    exact (Iso.homCongr e (Iso.refl M)).subsingleton_congr.1 (hN (i - a) (by lia))⟩

/-- If `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁[1]` is distinguished and `X₁`, `X₃` satisfy `highHomVanishing M`, then so
does `X₂`. -/
instance : (highHomVanishing M).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT ⟨N₁, h₁⟩ ⟨N₃, h₃⟩ => by
    refine ⟨max N₁ N₃, fun i hi => ⟨fun f g => ?_⟩⟩
    have hT' := Triangle.shift_distinguished T hT (-i)
    have key : ∀ f : T.obj₂⟦-i⟧ ⟶ M,
        ∃ w : ((shiftFunctor (Triangle C) (-i)).obj T).obj₃ ⟶ M,
          f = ((shiftFunctor (Triangle C) (-i)).obj T).mor₂ ≫ w := fun f =>
      Triangle.yoneda_exact₂ _ hT' f ((h₁ i (le_trans (le_max_left _ _) hi)).elim _ _)
    obtain ⟨w, rfl⟩ := key f
    obtain ⟨w', rfl⟩ := key g
    rw [(h₃ i (le_trans (le_max_right _ _) hi)).elim w w'])

/-- `highHomVanishing M` is a triangulated subcategory. -/
instance : (highHomVanishing M).IsTriangulated where

/-- Let `X ⟶ Y ⟶ Z ⟶ X[1]` be distinguished. If `Hom(P[-n], X) = 0` for `n ≥ N` and
`Hom(P[-n], Y) = 0` for all `n`, then `Hom(P[-n], Z) = 0` for `n + 1 ≥ N`. -/
private theorem subsingleton_hom_obj₃ {T : Triangle C} (hT : T ∈ distTriang C) {P : C} {N : ℤ}
    (h₁ : ∀ n : ℤ, N ≤ n → Subsingleton (P⟦-n⟧ ⟶ T.obj₁))
    (h₂ : ∀ n : ℤ, Subsingleton (P⟦-n⟧ ⟶ T.obj₂)) (n : ℤ) (hn : N ≤ n + 1) :
    Subsingleton (P⟦-n⟧ ⟶ T.obj₃) := by
  have hs : Subsingleton (P⟦-n⟧ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
    DCAG.DerivedTruncation.subsingleton_hom_shift_one_of_subsingleton_hom (-n) (-(n + 1))
      (by lia) (h₁ (n + 1) hn)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₃ _ hT x (hs.elim _ _)
  rw [hv, (h₂ n).elim v 0, zero_comp]

/-- Let `X ⟶ Y ⟶ Z ⟶ X[1]` be distinguished. If `Hom(P, X) = 0` and `Hom(P, Z) = 0`, then
`Hom(P, Y) = 0`. -/
private theorem subsingleton_hom_obj₂ {T : Triangle C} (hT : T ∈ distTriang C) {P : C}
    (h₁ : Subsingleton (P ⟶ T.obj₁)) (h₃ : Subsingleton (P ⟶ T.obj₃)) :
    Subsingleton (P ⟶ T.obj₂) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨v, hv⟩ := Triangle.coyoneda_exact₂ _ hT x (h₃.elim _ _)
  rw [hv, h₁.elim v 0, zero_comp]

end CategoryTheory.Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The condition on `E` in `D_QCoh(𝒪_X)` that for every compact object `P` of `D_QCoh(𝒪_X)` the
group `Hom(P[-i], E)` vanishes for large `i`. -/
def HighHomVanishingOnCompact (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (E : DerivedCategory (Modules.{u, u} B S hS X hX)) : Prop :=
  ∀ P : QuasicoherentDerivedCategory.{u, u} B S hS X hX, IsCompactObject.{u} P →
    highHomVanishing E P.obj

/-- Let `X` be an affine algebraic space and `E` in `D_QCoh(𝒪_X)` such that `Hom(P[-i], E) = 0` for
every compact `P` and large `i`. Then `E` is bounded above. -/
theorem exists_isLE_of_highHomVanishing_of_isAffineSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
    (hXa : IsAffineSpace B S hS X) (E : QuasicoherentDerivedCategory.{u, u} B S hS X hX)
    (hE : HighHomVanishingOnCompact X hX E.obj) : ∃ a : ℤ, E.obj.IsLE a := by
  obtain ⟨T₀, hT₀, ⟨i⟩⟩ := hXa
  have hT := isTerminalChartOfIso (B := B) (S := S) (hS := hS) T₀ i
  have hTa : IsAffineChart B S hS X (chartOfIso B S hS T₀ i) := hT₀
  obtain ⟨N, hN⟩ := hE _ (isCompactObject_unitQuasicoherent (hX := hX) _ hT hTa)
  refine ⟨N - 1, ?_⟩
  rw [DerivedCategory.isLE_iff]
  intro q hq
  refine isZero_homology_of_forall_homFromUnit_eq_zero _ hT hTa E.obj E.property q fun g => ?_
  exact ((subsingleton_hom_shift_neg_iff (X := ⟨X, hX⟩) _ _ q).1 (hN q (by lia))).elim _ _

/-- The ring of global functions on an algebraic space: compatible families of sections of the
structure sheaf of its small étale site. -/
local notation "globalRing " hX:max =>
  DCAG.Cohomology.SiteModules.GlobalSectionRing
    (DCAG.SheafOfModules.Tensor.ringSheaf
      (AlgebraicGeometry.RingedSite.O (smallEtaleRingedSite _ _ _ _ hX)))

section Step

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with intersection `P` and `V` affine,
and `K(l)` a Koszul complex on `V` that vanishes on `P`. Its extension by zero to `W` is a compact
object of `D_QCoh(𝒪_W)`. -/
private theorem exists_isCompactObject_shriek_koszul
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (l : List (globalRing (edsEtale B S hS hsq).2))
    (hl : IsZero ((edsDerivedRestrictSnd B S hS hsq).obj (koszul (edsEtale B S hS hsq).2 l))) :
    ∃ K' : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2, IsCompactObject.{u} K' ∧
      K'.obj = (edsDerivedShriekEtale B S hS hsq).obj (koszul (edsEtale B S hS hsq).2 l) := by
  have hVq := isQuasiCompact_edsEtaleHom B S hS (hsq := hsq) hWqs hVa.isQuasiCompactSpace
  have hVs := isQuasiSeparated_edsEtaleHom B S hS (hsq := hsq)
    (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hVa)
  obtain ⟨T₀, hT₀, ⟨i⟩⟩ := hVa
  have hT := isTerminalChartOfIso (B := B) (S := S) (hS := hS) T₀ i
  have hTa : IsAffineChart B S hS V (chartOfIso B S hS T₀ i) := hT₀
  have := isIso_derivedShriekToPushforwardEtale B S hS hsq _ hl
  refine ⟨⟨_, (QcohDerived B S hS W).prop_of_iso
    (asIso (derivedShriekToPushforwardEtale B S hS hsq _ hl)).symm
    (qcohDerived_derivedModulePushforward_obj B S hS _ hVq hVs _ (qcohDerived_koszul l))⟩, ?_, rfl⟩
  exact isCompactObject_of_isQcohCompact B S hS W _ (isQcohCompact_lowerShriek _ _
    (isQcohCompact_of_isCompactObject B S hS (edsEtale B S hS hsq)
      (koszulQuasicoherent (edsEtale B S hS hsq).2 l)
      (isCompactObject_koszulQuasicoherent _ hT hTa l)))

/-- Let `K` be a complex on `V` and `C` one on `W`. If `Hom((j_! K)[-n], C) = 0`, then every
morphism `K ⟶ C|_V[n]` is zero. -/
private theorem eq_zero_of_subsingleton_hom_shriek
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (K : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2))
    (C : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) (n : ℤ)
    (h : Subsingleton (((edsDerivedShriekEtale B S hS hsq).obj K)⟦-n⟧ ⟶ C))
    (x : K ⟶ ((edsDerivedRestrictEtale B S hS hsq).obj C)⟦n⟧) : x = 0 := by
  let adjS := (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory
  let φ := ((edsDerivedRestrictEtale B S hS hsq).commShiftIso n).app C
  have : Subsingleton (K ⟶ (edsDerivedRestrictEtale B S hS hsq).obj (C⟦n⟧)) :=
    (adjS.homEquiv _ _).symm.subsingleton_congr.2
      ((subsingleton_hom_shift_neg_iff (X := W) _ C n).1 h)
  have hx : x = (x ≫ φ.inv) ≫ φ.hom := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hx, this.elim (x ≫ φ.inv) 0, zero_comp]

/-- Let `C` in `D_QCoh(𝒪_W)` vanish on `U`, and let `l` be functions on `V` whose Koszul complex
vanishes on the intersection `P`, with `P` the locus where some function of `l` is a unit. If
`Hom(j_! K(l)[-n], C) = 0` for `n ≥ N`, then `C` is in degrees `< N`. -/
private theorem isLE_of_subsingleton_hom_shriek_koszul
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (l : List (globalRing (edsEtale B S hS hsq).2))
    (ha : ∀ U : SmallEtale B S hS V, (∃ a ∈ l, IsUnit (a.1 (op U))) →
      ∃ U' : SmallEtale B S hS (edsInter B S hS hsq).1,
        Nonempty ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
          (isEtale_edsSnd B S hS hsq)).obj U' ≅ U))
    (C : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) (hCq : QcohDerived B S hS W C)
    (hC : IsZero ((edsDerivedRestrictOpen B S hS hsq).obj C)) (N : ℤ)
    (h : ∀ n : ℤ, N ≤ n → Subsingleton
      (((edsDerivedShriekEtale B S hS hsq).obj (koszul (edsEtale B S hS hsq).2 l))⟦-n⟧ ⟶ C)) :
    C.IsLE (N - 1) := by
  obtain ⟨T₀, hT₀, ⟨i⟩⟩ := hVa
  have hT := isTerminalChartOfIso (B := B) (S := S) (hS := hS) T₀ i
  have hTa : IsAffineChart B S hS V (chartOfIso B S hS T₀ i) := hT₀
  have hMP : IsZero ((edsDerivedRestrictSnd B S hS hsq).obj
      ((edsDerivedRestrictEtale B S hS hsq).obj C)) :=
    ((etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq)
      (isEtale_edsFst B S hS hsq)).mapDerivedCategory.map_isZero hC).of_iso
      ((edsDerivedRestrictInterIso B S hS hsq).app C)
  have hMH := isZero_homology_of_hom_koszul_eq_zero (X := V) (hX := (edsEtale B S hS hsq).2)
    _ hT hTa (N ≤ ·) l _ (derivedQuasicoherent_etaleModulePullback B S hS _ _ C hCq)
    (vanishesWhereUnit_of_isZero_restrict (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq) l ha
      _ hMP) fun n hn => eq_zero_of_subsingleton_hom_shriek hsq _ C n (h n hn)
  rw [DerivedCategory.isLE_iff]
  intro q hq
  refine isZero_of_isZero_restrict_eds B S hS hsq _ ?_ ?_
  · exact ((DerivedCategory.homologyFunctor _ q).map_isZero hC).of_iso
      (((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategoryHomologyIso q).app C).symm
  · exact (hMH q (show N ≤ q by lia)).of_iso
      (((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategoryHomologyIso q).app C).symm

/-- Let `E ⟶ Rj_*(E|_U) ⟶ C` be distinguished with `C` in `D_QCoh(𝒪_W)` bounded above, and `Q` a
perfect complex on `W`. If `Hom(Q[-i], E) = 0` for large `i`, then `Hom(Q|_U[-i], E|_U) = 0` for
large `i`. -/
private theorem highHomVanishing_restrictOpen_obj
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hWqc : IsQuasiCompactSpace B S hS W.1)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    {E C : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)}
    {g : (derivedModulePushforward B S hS (edsOpenHom B S hS hsq)).obj
      ((edsDerivedRestrictOpen B S hS hsq).obj E) ⟶ C} {h : C ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((etaleDerivedModuleAdjunction B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).unit.app E) g h ∈ distTriang _)
    (hCq : QcohDerived B S hS W C) {c : ℤ} (hC : C.IsLE c)
    (Q : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2) (hQc : IsCompactObject.{u} Q)
    (hQ : highHomVanishing E Q.obj) :
    highHomVanishing ((edsDerivedRestrictOpen B S hS hsq).obj E)
      ((edsDerivedRestrictOpen B S hS hsq).obj Q.obj) := by
  obtain ⟨b, hb⟩ := exists_hom_eq_zero_of_isCompactObject W hWqc hWqs Q hQc
  obtain ⟨N, hN⟩ := hQ
  refine ⟨max N (c + b), fun k hk => ?_⟩
  have hCk : (C⟦k⟧).IsLE (-b) :=
    have : (C⟦k⟧).IsLE (c - k) :=
      DerivedCategory.TStructure.t.isLE_shift C c k (c - k) (add_sub_cancel k c)
    DerivedCategory.TStructure.t.isLE_of_le _ (c - k) (-b) (by clear * - hk; lia)
  have h₃ : Subsingleton (Q.obj⟦-k⟧ ⟶ C) := (subsingleton_hom_shift_neg_iff Q.obj C k).2
    (subsingleton_of_forall_eq 0 (hb (C⟦k⟧) (qcohDerived_shift C k hCq) hCk))
  have h₂ := subsingleton_hom_obj₂ hT (hN k (le_trans (le_max_left _ _) hk)) h₃
  have := ((etaleDerivedModuleAdjunction B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)).homEquiv _ _).subsingleton_congr.2 h₂
  exact ((((edsDerivedRestrictOpen B S hS hsq).commShiftIso (-k)).app Q.obj).homCongr
    (Iso.refl _)).subsingleton_congr.1 this

/-- In the situation of `highHomVanishing_restrictOpen_obj`, let `Hom(Q[-i], E) = 0` for all perfect
`Q` on `W` and large `i`. Then `Hom(P[-i], E|_U) = 0` for all perfect `P` on `U` and large `i`. -/
private theorem highHomVanishingOnCompact_restrictOpen
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor) (hWqc : IsQuasiCompactSpace B S hS W.1)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    {E C : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)}
    {g : (derivedModulePushforward B S hS (edsOpenHom B S hS hsq)).obj
      ((edsDerivedRestrictOpen B S hS hsq).obj E) ⟶ C} {h : C ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((etaleDerivedModuleAdjunction B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).unit.app E) g h ∈ distTriang _)
    (hCq : QcohDerived B S hS W C) {c : ℤ} (hC : C.IsLE c)
    (hE : HighHomVanishingOnCompact W.1 W.2 E) :
    HighHomVanishingOnCompact _ _ ((edsDerivedRestrictOpen B S hS hsq).obj E) := by
  intro P hP
  obtain ⟨Q, hQc, ⟨eQ⟩⟩ := exists_isCompactObject_restrictOpen_iso_biprod_shift
    hsq hVa hUqc hWqs P hP
  let ι := (QcohDerived B S hS (edsOpen B S hS hsq)).ι
  let eL : (edsDerivedRestrictOpen B S hS hsq).obj Q.obj ≅ ι.obj (P ⊞ P⟦(1 : ℤ)⟧) :=
    ((quasicoherentDerivedEtalePullbackCompιIso B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).app Q).symm ≪≫ ι.mapIso eQ
  have r : Retract P.obj (ι.obj (P ⊞ P⟦(1 : ℤ)⟧)) :=
    (Retract.mk (biprod.inl : P ⟶ P ⊞ P⟦(1 : ℤ)⟧) biprod.fst biprod.inl_fst).map ι
  exact (highHomVanishing _).prop_of_retract r ((highHomVanishing _).prop_of_iso eL
    (highHomVanishing_restrictOpen_obj hsq hWqc hWqs hT hCq hC Q hQc (hE Q hQc)))

/-- Let `E` in `D_QCoh(𝒪_W)` satisfy `Hom(P[-i], E) = 0` for all perfect `P` and large `i`. The cone
of `E ⟶ Rj_*(E|_U)` is bounded above. -/
private theorem exists_isLE_cone_unit_restrictOpen
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    {E C : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)}
    {g : (derivedModulePushforward B S hS (edsOpenHom B S hS hsq)).obj
      ((edsDerivedRestrictOpen B S hS hsq).obj E) ⟶ C} {h : C ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((etaleDerivedModuleAdjunction B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).unit.app E) g h ∈ distTriang _)
    (hCq : QcohDerived B S hS W C) (hE : HighHomVanishingOnCompact W.1 W.2 E) :
    ∃ c : ℤ, C.IsLE c := by
  obtain ⟨l, ha, hb⟩ := exists_list_globalRing_unitLocus B S hS hsq hVa hUqc hWqs
  have hl := isZero_restrictSnd_koszul hsq l hb
  obtain ⟨K', hK', hK⟩ := exists_isCompactObject_shriek_koszul hsq hVa hWqs l hl
  obtain ⟨N, hN⟩ := hE K' hK'
  let L := edsDerivedRestrictOpen B S hS hsq
  let adjD := etaleDerivedModuleAdjunction B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)
  have := isIso_etaleDerivedModuleAdjunction_counit_of_mono B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)
  have hC : IsZero (L.obj C) := Triangle.isZero₃_of_isIso₁ _ (L.map_distinguished _ hT)
    (ObjectProperty.isIso_map_unit_of_isIso_counit adjD E inferInstance)
  have h₂ (n : ℤ) : Subsingleton (K'.obj⟦-n⟧ ⟶
      (derivedModulePushforward B S hS (edsOpenHom B S hS hsq)).obj (L.obj E)) := by
    have hz : IsZero (L.obj (K'.obj⟦-n⟧)) := ((shiftFunctor _ (-n)).map_isZero
      (hK ▸ isZero_restrictOpen_derivedShriekEtale B S hS hsq _ hl)).of_iso
      ((L.commShiftIso (-n)).app K'.obj)
    exact (adjD.homEquiv _ _).symm.subsingleton_congr.2 ⟨fun a b => hz.eq_of_src a b⟩
  exact ⟨_, isLE_of_subsingleton_hom_shriek_koszul hsq hVa l ha C hCq hC (N - 1) fun n hn =>
    hK ▸ subsingleton_hom_obj₃ hT hN h₂ n (by clear * - hn; lia)⟩

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-compact and
quasi-separated, `U` quasi-compact and `V` affine. If the vanishing of `Hom(P[-i], E)` for large `i`
and all perfect `P` implies on `U` that `E` is bounded above, then it does so on `W`. -/
theorem exists_isLE_of_highHomVanishing_of_eds
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hWqc : IsQuasiCompactSpace B S hS W.1)
    (hIH : ∀ E : QuasicoherentDerivedCategory.{u, u} B S hS (edsOpen B S hS hsq).1
      (edsOpen B S hS hsq).2, HighHomVanishingOnCompact _ _ E.obj → ∃ a : ℤ, E.obj.IsLE a)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)
    (hE : HighHomVanishingOnCompact W.1 W.2 E.obj) : ∃ a : ℤ, E.obj.IsLE a := by
  let j := edsOpenHom B S hS hsq
  have hj : IsEtale B S hS j.hom := isEtale_edsOpenHom B S hS hsq
  have hUq := isQuasiCompact_edsOpenHom B S hS (hsq := hsq) hWqs hUqc
  have hUs := isQuasiSeparated_edsOpenHom B S hS hsq
  have hEU := derivedQuasicoherent_etaleModulePullback B S hS j hj E.obj E.property
  obtain ⟨C, g, h, hT⟩ :=
    distinguished_cocone_triangle ((etaleDerivedModuleAdjunction B S hS j hj).unit.app E.obj)
  have hCq : QcohDerived B S hS W C := (QcohDerived B S hS W).ext_of_isTriangulatedClosed₃ _ hT
    E.property (qcohDerived_derivedModulePushforward_obj B S hS j hUq hUs _ hEU)
  obtain ⟨c, hc⟩ := exists_isLE_cone_unit_restrictOpen hsq hVa hUqc hWqs hT hCq hE
  obtain ⟨m, hm⟩ := hIH ((quasicoherentDerivedEtalePullback B S hS j hj).obj E)
    (highHomVanishingOnCompact_restrictOpen hsq hVa hUqc hWqc hWqs hT hCq hc hE)
  obtain ⟨N, hN⟩ := exists_isLE_derivedModulePushforward_obj j hUq hUs hWqc
  have hR := hN _ hEU m hm
  have h₁ : (C⟦(-1 : ℤ)⟧).IsLE (c + 1) :=
    DerivedCategory.TStructure.t.isLE_shift C c (-1) (c + 1) (by ring)
  have h₁' : (C⟦(-1 : ℤ)⟧).IsLE (max (c + 1) (m + N)) :=
    DerivedCategory.TStructure.t.isLE_of_le _ _ _ (le_max_left _ _)
  have h₂ : ((derivedModulePushforward B S hS j).obj
      ((etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory.obj E.obj)).IsLE
        (max (c + 1) (m + N)) :=
    DerivedCategory.TStructure.t.isLE_of_le _ _ _ (le_max_right _ _)
  exact ⟨_, DerivedCategory.TStructure.t.isLE₂ _ (inv_rot_of_distTriang _ hT) _ h₁' h₂⟩

end Step

attribute [-instance] CategoryTheory.Limits.Types.instHasPushoutsType in
/-- Let `X` be a quasi-compact quasi-separated algebraic space and `E` in `D_QCoh(𝒪_X)`. If for
every compact `P` in `D_QCoh(𝒪_X)` the group `Hom(P[-i], E)` vanishes for large `i`, then `E` is
bounded above. -/
theorem exists_isLE_of_highHomVanishingOnCompact (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hE : HighHomVanishingOnCompact X.1 X.2 E.obj) : ∃ a : ℤ, E.obj.IsLE a :=
  qcqs_induction_on_self B S hS X hqc hqs
    (fun Z _ => ∀ hZ' : IsAlgebraicSpace B S hS Z,
      ∀ E : QuasicoherentDerivedCategory.{u, u} B S hS Z hZ',
        HighHomVanishingOnCompact Z hZ' E.obj → ∃ a : ℤ, E.obj.IsLE a)
    (fun _ hV _ E hE => exists_isLE_of_highHomVanishing_of_isAffineSpace hV E hE)
    (fun _ _ _ _ _ hsq hWqc hWqs hUqc hVa hPU _ _ _ E hE =>
      exists_isLE_of_highHomVanishing_of_eds hsq hVa hUqc hWqs hWqc
        (hPU hsq.isOpenSubspace.1) E hE)
    X.2 E hE

/-- Let `G` be a compact weak generator of `D_QCoh(𝒪_X)` with `Hom(G[-i], E) = 0` for large `i`.
Then for every compact `P` in `D_QCoh(𝒪_X)` the group `Hom(P[-i], E)` vanishes for large `i`. -/
theorem highHomVanishingOnCompact_of_generator {X : AlgebraicSpaces B S hS}
    (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hGc : IsCompactObject.{u} G)
    (hG : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : highHomVanishing E G.obj) :
    HighHomVanishingOnCompact X.1 X.2 E := fun P hP => by
  have := ObjectProperty.isStableUnderRetracts_inverseImage (highHomVanishing E)
    (QcohDerived B S hS X).ι
  exact prop_of_isCompactObject_of_isWeakTriangulatedGenerator G hGc hG
    ((highHomVanishing E).inverseImage (QcohDerived B S hS X).ι) hE P hP

end AlgebraicGeometry.Space

end
