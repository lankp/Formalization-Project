/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/SmoothFormallySmoothTag.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules;
proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FormallySmooth.Defs
public import SchemeTheory.MorphismsOfSchemes.Smooth.CechCocycle
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The infinitesimal lifting criterion for smoothness

A morphism of schemes is smooth if and only if it is locally of finite presentation and formally
smooth ([Stacks Project, Tag 02H6]).  This file proves that a smooth morphism is formally smooth.

## Main results

* `DCAG.Smooth.formallySmoothScheme_of_smooth`: a smooth morphism of schemes is formally
  smooth.

## Implementation notes

Fix a first-order thickening `i : T ⟶ T'` of affine schemes and a lifting problem presented by `a :
T ⟶ X` and `h : T' ⟶ S`. By `DCAG.Smooth.exists_fin_basicOpen_chart_lift` there is a standard
covering `T' = ⋃ D(g j)` and over each member a solution `b j` of the restricted problem mapping
into an affine chart `W j` of `f` lying over an affine open `V j` of `S`. The solutions need not
agree on the overlaps. Their differences form a Čech 1-cocycle of the linear maps from the sections
of `a^*Ω_{X/S}` to the conormal module of `i`. It is a coboundary, since `T` is affine, and
subtracting the corresponding cochain gives solutions that agree.

Two indexing points. The member of the covering attached to a tuple is cut out by
`DCAG.Smooth.cechSection`, which carries the factor `1` that the untwisted Čech complex
localizes at; so the member attached to a one-element tuple is `D(g j)` only up to the equality
`DCAG.Smooth.basicOpen_cechSection_single`, and the solutions are restricted to it rather than
used directly. And the local solutions are indexed by an element of `Fin n` rather than by a
position in the tuple, because the position occurs in the type of the solution and so could not be
rewritten along the face maps.

## References

* [Stacks Project, Tag 01EO](https://stacks.math.columbia.edu/tag/01EO)
* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
* [Stacks Project, Tag 02H0](https://stacks.math.columbia.edu/tag/02H0)
* [Stacks Project, Tag 02H6](https://stacks.math.columbia.edu/tag/02H6)
* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.RingTheory.CechAcyclicity

universe u

namespace DCAG.Smooth

/-! ### Differences of local solutions -/

section LocalLift

variable {X S T T' : Scheme.{u}} {f : X ⟶ S} {i : T ⟶ T'}
  (hi : Thickenings.IsFirstOrderThickening i) {a : T ⟶ X} {h : T' ⟶ S}
  {V V₂ : S.Opens} {W W₂ : X.Opens} [IsAffine T'] {c c' : Γ(T', (⊤ : T'.Opens))}
  {b₁ b₂ b₃ : ((T'.basicOpen c : T'.Opens) : Scheme.{u}) ⟶ X}

omit [IsAffine T'] in
/-- Restricting twice is restricting once. -/
private theorem homOfLE_homOfLE_comp {U U' U'' : T'.Opens} (h₁ : U'' ≤ U') (h₂ : U' ≤ U)
    (b : (U : Scheme.{u}) ⟶ X) :
    T'.homOfLE h₁ ≫ T'.homOfLE h₂ ≫ b = T'.homOfLE (h₁.trans h₂) ≫ b := by
  rw [← Category.assoc, Scheme.homOfLE_homOfLE]

/-- The difference of two local solutions in one affine chart is induced by a linear map. -/
private theorem exists_isDiff (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hWV : W ≤ f ⁻¹ᵁ V)
    (h₁ : IsLocalLift f i a h W b₁) (h₂ : IsLocalLift f i a h W b₂) :
    ∃ θ : ConormalHom f a hi c, IsDiff hi hWV h₁ h₂ θ :=
  exists_linearMap_liftDiffDerivation_basicOpen f hi c hV hW hWV h₁.le_preimage h₁.top_le_comp
    (h₁.top_le_base hWV) h₁.comm h₁.comp h₂.comp h₁.restrict_comp h₂.restrict_comp h₁.top_le
    h₂.top_le

namespace IsDiff

variable {hWV : W ≤ f ⁻¹ᵁ V} {hi}

/-- Only one linear map induces a given difference. -/
private theorem unique (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    {h₁ : IsLocalLift f i a h W b₁} {h₂ : IsLocalLift f i a h W b₂}
    {θ θ' : ConormalHom f a hi c}
    (hθ : IsDiff hi hWV h₁ h₂ θ) (hθ' : IsDiff hi hWV h₁ h₂ θ') : θ = θ' := by
  have : IsAffine ((T'.basicOpen c : T'.Opens) : Scheme.{u}) :=
    (isAffineOpen_top T').basicOpen c
  let := thickeningKerModule (isFirstOrderThickening_morphismRestrict hi (T'.basicOpen c))
  let := moduleOfTopIso (i ⁻¹ᵁ T'.basicOpen c) (RingHom.ker (i ∣_ T'.basicOpen c).appTop.hom)
  exact hom_ext_pullbackD f a (isAffine_preimage_of_isAffine hi (T'.basicOpen c)) hV hW hWV
    h₁.le_preimage _ fun bb ↦ (hθ bb).trans (hθ' bb).symm

/-- The differences of three local solutions add up. -/
private theorem add {h₁ : IsLocalLift f i a h W b₁} {h₂ : IsLocalLift f i a h W b₂}
    {h₃ : IsLocalLift f i a h W b₃} {θ θ' : ConormalHom f a hi c}
    (hθ : IsDiff hi hWV h₁ h₂ θ) (hθ' : IsDiff hi hWV h₂ h₃ θ') :
    IsDiff hi hWV h₁ h₃ (θ + θ') := by
  have : IsAffine ((T'.basicOpen c : T'.Opens) : Scheme.{u}) :=
    (isAffineOpen_top T').basicOpen c
  exact fun bb ↦ (congrArg₂ (· + ·) (hθ bb) (hθ' bb)).trans
    (liftDiffDerivation_add_apply f _ hWV _ _ _ _ h₂.comp _ _ h₂.restrict_comp _ _ h₂.top_le _
      bb).symm

/-- Interchanging the two solutions changes the sign. -/
private theorem neg {h₁ : IsLocalLift f i a h W b₁} {h₂ : IsLocalLift f i a h W b₂}
    {θ : ConormalHom f a hi c} (hθ : IsDiff hi hWV h₁ h₂ θ) : IsDiff hi hWV h₂ h₁ (-θ) := by
  have : IsAffine ((T'.basicOpen c : T'.Opens) : Scheme.{u}) :=
    (isAffineOpen_top T').basicOpen c
  exact fun bb ↦ (congrArg Neg.neg (hθ bb)).trans
    (liftDiffDerivation_neg_apply f _ hWV _ _ _ _ _ _ _ _ _ bb).symm

/-- Two local solutions with difference zero are equal. -/
private theorem eq_of_zero (hW : IsAffineOpen W) {h₁ : IsLocalLift f i a h W b₁}
    {h₂ : IsLocalLift f i a h W b₂}
    (hθ : IsDiff hi hWV h₁ h₂ (0 : ConormalHom f a hi c)) : b₁ = b₂ := by
  have : IsAffine ((T'.basicOpen c : T'.Opens) : Scheme.{u}) :=
    (isAffineOpen_top T').basicOpen c
  exact eq_of_liftDiffDerivation_eq_zero f _ hWV h₁.top_le_comp (h₁.top_le_base hWV) hW h₁.comm
    h₁.comp h₂.comp h₁.restrict_comp h₂.restrict_comp h₁.top_le h₂.top_le
    (DFunLike.ext _ _ fun bb ↦ (hθ bb).symm)

end IsDiff

/-- A local solution can be changed by any linear map. -/
private theorem exists_isLocalLift_isDiff (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hWV : W ≤ f ⁻¹ᵁ V) (h₂ : IsLocalLift f i a h W b₂)
    (θ : ConormalHom f a hi c) :
    ∃ (b : ((T'.basicOpen c : T'.Opens) : Scheme.{u}) ⟶ X) (h₁ : IsLocalLift f i a h W b),
      IsDiff hi hWV h₁ h₂ θ := by
  have : IsAffine ((T'.basicOpen c : T'.Opens) : Scheme.{u}) :=
    (isAffineOpen_top T').basicOpen c
  let := thickeningKerModule (isFirstOrderThickening_morphismRestrict hi (T'.basicOpen c))
  obtain ⟨b, hb, hbf, hba, hd⟩ := exists_lift_of_derivation f
    (isFirstOrderThickening_morphismRestrict hi (T'.basicOpen c)) hWV h₂.top_le_comp
    (h₂.top_le_base hWV) hV hW h₂.comm (derivationOfLinearMapOpensTop f a hWV h₂.le_preimage
      h₂.top_le_comp (RingHom.ker (i ∣_ T'.basicOpen c).appTop.hom) θ)
    h₂.comp h₂.restrict_comp h₂.top_le
  exact ⟨b, ⟨hbf, hba, hb⟩, fun bb ↦ (congrArg (fun d ↦ d bb) hd).symm⟩

/-- The restriction of a linear map induces the difference of the restricted solutions, in any
chart into which they map. -/
private theorem IsDiff.restrict [LocallyOfFinitePresentation f] {hi} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) {hWV : W ≤ f ⁻¹ᵁ V} (hW₂V₂ : W₂ ≤ f ⁻¹ᵁ V₂)
    {h₁ : IsLocalLift f i a h W b₁} {h₂ : IsLocalLift f i a h W b₂} {θ : ConormalHom f a hi c}
    (hθ : IsDiff hi hWV h₁ h₂ θ) (hcc' : T'.basicOpen c' ≤ T'.basicOpen c)
    {b₁' b₂' : ((T'.basicOpen c' : T'.Opens) : Scheme.{u}) ⟶ X}
    (h₁' : IsLocalLift f i a h W₂ b₁') (h₂' : IsLocalLift f i a h W₂ b₂')
    (e₁ : T'.homOfLE hcc' ≫ b₁ = b₁') (e₂ : T'.homOfLE hcc' ≫ b₂ = b₂')
    {ψ : ConormalHom f a hi c'} (hψ : IsRes hi hcc' θ ψ) : IsDiff hi hW₂V₂ h₁' h₂' ψ :=
  liftDiffDerivation_spec_restrict_chart f hi c c' hcc' hV hW hWV hW₂V₂ h₁.le_preimage
    h₁.top_le_comp (h₁.top_le_base hWV) h₁.comm h₁.comp h₂.comp h₁.restrict_comp h₂.restrict_comp
    h₁.top_le h₂.top_le e₁ e₂ h₁'.le_preimage h₁'.top_le_comp (h₁'.top_le_base hW₂V₂) h₁'.comm
    h₁'.comp h₂'.comp h₁'.restrict_comp h₂'.restrict_comp h₁'.top_le h₂'.top_le θ hθ ψ hψ

/-- The differences of three local solutions, taken over the overlaps in the charts of the first
solution of each, satisfy the cocycle identity after restriction. -/
private theorem IsDiff.cocycle [LocallyOfFinitePresentation f] {hi} {n : ℕ}
    {g : Fin n → Γ(T', (⊤ : T'.Opens))} {V : Fin n → S.Opens} {W : Fin n → X.Opens}
    (hV : ∀ j, IsAffineOpen (V j)) (hW : ∀ j, IsAffineOpen (W j)) {hWV : ∀ j, W j ≤ f ⁻¹ᵁ V j}
    {b : ∀ j, ((T'.basicOpen (g j) : T'.Opens) : Scheme.{u}) ⟶ X}
    (L : ∀ j, IsLocalLift f i a h (W j) (b j))
    {θ : ∀ x : Fin 2 → Fin n, ConormalHom f a hi (cechSection g x)}
    (hθ : ∀ x, IsDiff hi (hWV (x 0)) ((L (x 0)).restrict (basicOpen_cechSection_le g x 0))
      (((L (x 1)).restrict (basicOpen_cechSection_le g x 1)).chart hi
        ((L (x 0)).restrict (basicOpen_cechSection_le g x 0))) (θ x))
    (y : Fin 3 → Fin n) {ψ : Fin 3 → ConormalHom f a hi (cechSection g y)}
    (hψ : ∀ k, IsRes hi (basicOpen_cechSection_le_face g y k)
      (θ fun l ↦ y (k.succAbove l)) (ψ k)) :
    ψ 0 - ψ 1 + ψ 2 = 0 := by
  have M (k : Fin 3) := ((L (y k)).restrict (basicOpen_cechSection_le g y k)).chart hi
    ((L (y 0)).restrict (basicOpen_cechSection_le g y 0))
  have d (k : Fin 3) : IsDiff hi (hWV (y 0)) (M (k.succAbove 0)) (M (k.succAbove 1)) (ψ k) :=
    (hθ fun l ↦ y (k.succAbove l)).restrict (hV _) (hW _) _ (basicOpen_cechSection_le_face g y k)
      _ _ (homOfLE_homOfLE_comp _ _ _) (homOfLE_homOfLE_comp _ _ _) (hψ k)
  have d₀ : IsDiff hi (hWV (y 0)) (M 1) (M 2) (ψ 0) := d 0
  have d₁ : IsDiff hi (hWV (y 0)) (M 0) (M 2) (ψ 1) := d 1
  have d₂ : IsDiff hi (hWV (y 0)) (M 0) (M 1) (ψ 2) := d 2
  have key {G : Type u} [AddCommGroup G] {p q r : G} (h : r + p = q) : p - q + r = 0 := by
    rw [← h]
    abel
  exact key ((d₂.add d₀).unique (hV _) (hW _) d₁)

/-- Two corrected local solutions agree over `O = D(c)` if the restrictions of the corrections
differ by the difference of the solutions which they correct. -/
private theorem IsDiff.homOfLE_comp_eq [LocallyOfFinitePresentation f] {hi} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hV₂ : IsAffineOpen V₂) (hW₂ : IsAffineOpen W₂) {hWV : W ≤ f ⁻¹ᵁ V}
    {hW₂V₂ : W₂ ≤ f ⁻¹ᵁ V₂} {c₁ c₂ : Γ(T', (⊤ : T'.Opens))}
    (h₁ : T'.basicOpen c ≤ T'.basicOpen c₁) (h₂ : T'.basicOpen c ≤ T'.basicOpen c₂)
    {p₁ q₁ : ((T'.basicOpen c₁ : T'.Opens) : Scheme.{u}) ⟶ X}
    {p₂ q₂ : ((T'.basicOpen c₂ : T'.Opens) : Scheme.{u}) ⟶ X}
    {P₁ : IsLocalLift f i a h W p₁} {Q₁ : IsLocalLift f i a h W q₁}
    {P₂ : IsLocalLift f i a h W₂ p₂} {Q₂ : IsLocalLift f i a h W₂ q₂}
    {φ₁ : ConormalHom f a hi c₁} {φ₂ : ConormalHom f a hi c₂}
    (hφ₁ : IsDiff hi hWV P₁ Q₁ φ₁) (hφ₂ : IsDiff hi hW₂V₂ P₂ Q₂ φ₂)
    {R₁ : IsLocalLift f i a h W b₁} {R₂ : IsLocalLift f i a h W b₂}
    (e₁ : T'.homOfLE h₁ ≫ q₁ = b₁) (e₂ : T'.homOfLE h₂ ≫ q₂ = b₂)
    {θ ψ₁ ψ₂ : ConormalHom f a hi c} (hθ : IsDiff hi hWV R₁ R₂ θ)
    (hψ₁ : IsRes hi h₁ φ₁ ψ₁) (hψ₂ : IsRes hi h₂ φ₂ ψ₂) (e : ψ₂ - ψ₁ = θ)
    {O : T'.Opens} (hO : O = T'.basicOpen c) :
    T'.homOfLE (hO.le.trans h₁) ≫ p₁ = T'.homOfLE (hO.le.trans h₂) ≫ p₂ := by
  subst hO
  have d₁ := hφ₁.restrict hV hW hWV h₁ (P₁.restrict h₁) R₁ rfl e₁ hψ₁
  have d₂ := hφ₂.restrict hV₂ hW₂ hWV h₂ ((P₂.restrict h₂).chart hi R₁) R₂ rfl e₂ hψ₂
  have key {G : Type u} [AddCommGroup G] {p q r : G} (h : q - p = r) : p + r + -q = 0 := by
    rw [← h]
    abel
  have d := (d₁.add hθ).add d₂.neg
  rw [key e] at d
  exact d.eq_of_zero hW

end LocalLift

/-! ### The infinitesimal lifting criterion -/

/-- The inverse images of sections which generate the unit ideal generate the unit ideal. -/
private theorem span_range_appTop_eq_top {T T' : Scheme.{u}} (i : T ⟶ T') {n : ℕ}
    {g : Fin n → Γ(T', (⊤ : T'.Opens))} (hspan : Ideal.span (Set.range g) = ⊤) :
    Ideal.span (Set.range fun j ↦ i.appTop.hom (g j)) = ⊤ := by
  rw [show (Set.range fun j ↦ i.appTop.hom (g j)) = i.appTop.hom '' Set.range g from
    Set.range_comp _ _, ← Ideal.map_span, hspan, Ideal.map_top]

/-- The basic opens of one-element tuples cover an affine scheme if the sections generate the unit
ideal. -/
private theorem isOpenCover_basicOpen_cechSection {T' : Scheme.{u}} [IsAffine T'] {n : ℕ}
    {g : Fin n → Γ(T', (⊤ : T'.Opens))} (hspan : Ideal.span (Set.range g) = ⊤) :
    TopologicalSpace.IsOpenCover fun c : Fin 1 → Fin n ↦ T'.basicOpen (cechSection g c) := by
  refine top_le_iff.mp fun z _ ↦ ?_
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (((iSup_basicOpen_eq_top_iff_span_range_eq_top g).mpr hspan).ge
      (TopologicalSpace.Opens.mem_top z))
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨fun _ ↦ j, (basicOpen_cechSection_single g (fun _ ↦ j)).ge hj⟩

/-- Two one-element tuples are the faces of a two-element tuple. -/
private theorem exists_eq_succAbove {α : Type*} (c c' : Fin 1 → α) :
    ∃ x : Fin 2 → α, (fun m ↦ x ((1 : Fin 2).succAbove m)) = c ∧
      (fun m ↦ x ((0 : Fin 2).succAbove m)) = c' :=
  ⟨![c 0, c' 0], funext fun m ↦ (congrArg (fun k ↦ ![c 0, c' 0] ((1 : Fin 2).succAbove k))
      (Subsingleton.elim m 0)).trans (congrArg c (Subsingleton.elim 0 m)),
    funext fun m ↦ (congrArg (fun k ↦ ![c 0, c' 0] ((0 : Fin 2).succAbove k))
      (Subsingleton.elim m 0)).trans (congrArg c' (Subsingleton.elim 0 m))⟩

/-- The overlap of the members of the two faces of a two-element tuple is the member of the
tuple. -/
private theorem basicOpen_cechSection_face_inf {T' : Scheme.{u}} {n : ℕ}
    (g : Fin n → Γ(T', (⊤ : T'.Opens))) (x : Fin 2 → Fin n) :
    T'.basicOpen (cechSection g fun m ↦ x ((1 : Fin 2).succAbove m)) ⊓
        T'.basicOpen (cechSection g fun m ↦ x ((0 : Fin 2).succAbove m)) =
      T'.basicOpen (cechSection g x) :=
  (congrArg₂ (· ⊓ ·) (basicOpen_cechSection_single g _) (basicOpen_cechSection_single g _)).trans
    (basicOpen_cechSection_double g x).symm

/-- A linear map of an alternating sum of two terms. -/
private theorem map_alternatingSum_two {A M N : Type*} [CommRing A] [AddCommGroup M]
    [AddCommGroup N] {_ : Module A M} {_ : Module A N} (φ : M ≃ₗ[A] N) (r : Fin 2 → M) :
    φ (∑ j : Fin 2, (-1 : A) ^ (j : ℕ) • r j) = φ (r 0) - φ (r 1) := by
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- A linear map of an alternating sum of three terms. -/
private theorem map_alternatingSum_three {A M N : Type*} [CommRing A] [AddCommGroup M]
    [AddCommGroup N] {_ : Module A M} {_ : Module A N} (φ : M ≃ₗ[A] N) (r : Fin 3 → M) :
    φ (∑ j : Fin 3, (-1 : A) ^ (j : ℕ) • r j) = φ (r 0) - φ (r 1) + φ (r 2) := by
  simp [Fin.sum_univ_three, sub_eq_add_neg]

/-- If the differences of the local solutions of a covering are the coboundary of the linear maps
`φ`, the solutions corrected by these maps glue to a solution of the lifting problem. -/
private theorem exists_lift_of_isDiff {X S T T' : Scheme.{u}} {f : X ⟶ S} [IsAffine T'] {i : T ⟶ T'}
    {hi : Thickenings.IsFirstOrderThickening i} {a : T ⟶ X} {h : T' ⟶ S}
    [LocallyOfFinitePresentation f] {n : ℕ} {g : Fin n → Γ(T', (⊤ : T'.Opens))}
    (hspan : Ideal.span (Set.range g) = ⊤) {V : Fin n → S.Opens} {W : Fin n → X.Opens}
    (hV : ∀ j, IsAffineOpen (V j)) (hW : ∀ j, IsAffineOpen (W j)) {hWV : ∀ j, W j ≤ f ⁻¹ᵁ V j}
    {b : ∀ j, ((T'.basicOpen (g j) : T'.Opens) : Scheme.{u}) ⟶ X}
    (L : ∀ j, IsLocalLift f i a h (W j) (b j))
    {θ : ∀ x : Fin 2 → Fin n, ConormalHom f a hi (cechSection g x)}
    (hθ : ∀ x, IsDiff hi (hWV (x 0)) ((L (x 0)).restrict (basicOpen_cechSection_le g x 0))
      (((L (x 1)).restrict (basicOpen_cechSection_le g x 1)).chart hi
        ((L (x 0)).restrict (basicOpen_cechSection_le g x 0))) (θ x))
    {φ : ∀ x : Fin 1 → Fin n, ConormalHom f a hi (cechSection g x)}
    {ψ : ∀ x : Fin 2 → Fin n, Fin 2 → ConormalHom f a hi (cechSection g x)}
    (hψ : ∀ x k, IsRes hi (basicOpen_cechSection_le_face g x k)
      (φ fun l ↦ x (k.succAbove l)) (ψ x k))
    (e : ∀ x, ψ x 0 - ψ x 1 = θ x) : ∃ g' : T' ⟶ X, g' ≫ f = h ∧ i ≫ g' = a := by
  choose b' hb' hd using fun x : Fin 1 → Fin n ↦ exists_isLocalLift_isDiff hi (hV (x 0))
    (hW (x 0)) (hWV (x 0)) ((L (x 0)).restrict (basicOpen_cechSection_le g x 0)) (φ x)
  refine exists_lift_of_isOpenCover f i a h _ (isOpenCover_basicOpen_cechSection hspan) b'
    (fun x ↦ (hb' x).comp) (fun x ↦ (hb' x).restrict_comp) fun c c' ↦ ?_
  obtain ⟨x, rfl, rfl⟩ := exists_eq_succAbove c c'
  exact IsDiff.homOfLE_comp_eq (hV _) (hW _) (hV _) (hW _) (basicOpen_cechSection_le_face g x 1)
    (basicOpen_cechSection_le_face g x 0) (hd _) (hd _) (homOfLE_homOfLE_comp _ _ _)
    (homOfLE_homOfLE_comp _ _ _) (hθ x) (hψ x 1) (hψ x 0) (e x)
    (basicOpen_cechSection_face_inf g x)

/-- **A smooth morphism of schemes is formally smooth.** This is step (II) of the proof of
[Stacks Project, Tag 02H6].

Step (I), `DCAG.Smooth.exists_fin_basicOpen_chart_lift`, solves the lifting problem over the
members of a standard covering of the affine thickening, inside an affine chart of `f` for each
member. The differences of those solutions are read, by
`DCAG.Smooth.exists_linearMap_liftDiffDerivation_basicOpen`, as a 1-cochain of the Čech complex
of the covering with coefficients in the module of `Γ(T, ⊤)`-linear maps
`Γ(a^*Ω_{X/S}, ⊤) ⟶ 𝒞_{T/T'}`, the identification of the Čech terms being
`DCAG.Smooth.exists_cechHom` and of the Čech restriction maps
`DCAG.Smooth.cechHom_resAway`. It is a cocycle because, after
`DCAG.Smooth.liftDiffDerivation_spec_restrict_chart` has brought the three differences at a
triple overlap into one chart over that overlap, they add up; so
`DCAG.RingTheory.CechAcyclicity.cech_exact` writes it as a coboundary.
`DCAG.Smooth.derivationOfLinearMapOpensTop` turns the components of the resulting 0-cochain
into derivations in the charts of their members and
`DCAG.Smooth.exists_lift_of_derivation` corrects the local solutions by them; the corrected
solutions agree on the overlaps, by `DCAG.Smooth.eq_of_liftDiffDerivation_eq_zero`, and
`DCAG.Smooth.exists_lift_of_isOpenCover` glues them. -/
@[ega "IV 17.14.1" "partial", sga "3 III 0.16" "more general", sga "3 III 0.17" "more general"]
theorem formallySmoothScheme_of_smooth {X S : Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.Smooth f] : AlgebraicGeometry.FormallySmooth f := by
  intro T T' hT hT' i hi a h hcomm
  let := thickeningKerModule hi
  obtain ⟨n, g, hspan, hdata⟩ := exists_fin_basicOpen_chart_lift f hi a h hcomm
  choose V W hV hW hWV b hbf hba hbW using hdata
  have L (j) : IsLocalLift f i a h (W j) (b j) := ⟨hbf j, hba j, hbW j⟩
  have L' {m : ℕ} (x : Fin (m + 1) → Fin n) (k) :=
    (L (x k)).restrict (basicOpen_cechSection_le g x k)
  choose θ hθ using fun x : Fin 2 → Fin n ↦
    exists_isDiff hi (hV (x 0)) (hW (x 0)) (hWV (x 0)) (L' x 0) ((L' x 1).chart hi (L' x 0))
  choose Φ hΦ using fun {m : ℕ} (x : Fin (m + 1) → Fin n) ↦
    exists_cechHom f a hi (cechSection g x) _ (appTop_cechSection i g x)
  have hres {m : ℕ} (y : Fin (m + 2) → Fin n) (k) (z) := cechHom_resAway f a hi _ _
    (basicOpen_cechSection_le_face g y k) _ _ (appTop_cechSection i g _) (appTop_cechSection i g y)
    (dvd_face (fun j ↦ i.appTop.hom (g j)) 1 y k) (Φ _) (hΦ _) (Φ y) (hΦ y) z
  have hcocycle : cechD _ (fun j ↦ i.appTop.hom (g j)) 1 1 (fun x ↦ (Φ x).symm (θ x)) = 0 := by
    refine funext fun y ↦ (Φ y).injective (Eq.trans ?_ (map_zero (Φ y)).symm)
    have hψ (k) : IsRes hi (basicOpen_cechSection_le_face g y k) (θ fun l ↦ y (k.succAbove l))
        (Φ y (resAway _ (dvd_face _ 1 y k) ((Φ _).symm (θ fun l ↦ y (k.succAbove l))))) :=
      fun w ↦ (hres y k _ w).trans (congrArg (fun φ : ConormalHom f a hi _ ↦
        conormalResLE hi (basicOpen_cechSection_le_face g y k) (φ w)) ((Φ _).apply_symm_apply _))
    exact (congrArg (Φ y) (cechD_apply _ _ _ _ y)).trans
      ((map_alternatingSum_three (Φ y) _).trans (IsDiff.cocycle hV hW L hθ y hψ))
  obtain ⟨u, hu⟩ := cech_exact (fun j ↦ i.appTop.hom (g j)) (span_range_appTop_eq_top i hspan) 1 0 _
    hcocycle
  refine exists_lift_of_isDiff hspan hV hW L hθ (φ := fun x ↦ Φ x (u x))
    (ψ := fun x k ↦ Φ x (resAway _ (dvd_face _ 1 x k) (u _))) (fun x k ↦ hres x k _) fun x ↦ ?_
  exact (map_alternatingSum_two (Φ x) _).symm.trans ((congrArg (Φ x)
    ((cechD_apply _ _ _ u x).symm.trans (congrFun hu x))).trans ((Φ x).apply_symm_apply (θ x)))

end DCAG.Smooth

end
