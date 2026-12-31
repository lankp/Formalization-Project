/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.Retraction
public import Preliminaries.MoreOnAlgebra.Koszul.DiagonalIdeal
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasisPullback
public import SchemeTheory.Divisors.Koszul.CoordinateKernel
public import SchemeTheory.Divisors.Koszul.KoszulOfZeroScheme
public import SchemeTheory.EtaleCohomology.HenselianRings.EtaleLocalRingBaseChange

/-!
# The Koszul resolution of the diagonal of a scheme with coordinates

Let `p : X ⟶ S` be a separated morphism to an affine scheme, `L` an invertible module on `X` and
`s₀, …, sₙ` sections generating `L`. Suppose that the open where `s_i` does not vanish is affine
space over `S` with the coordinates `s_l / s_i`, `l ≠ i`. Let `K` be the kernel of the morphism
`𝒪_X^{n+1} ⟶ L` defined by the sections. On `X ×_S X` the composite
`pr₁^*K ⟶ 𝒪^{n+1} ⟶ pr₂^*L` vanishes exactly along the diagonal, and its Koszul complex is a
resolution of the structure sheaf of the diagonal.

## Main definitions

* `AlgebraicGeometry.diagonalHom`: the morphism `pr₁^*K ⟶ pr₂^*L`.

## Main results

* `AlgebraicGeometry.nonempty_exteriorPowerResolution_diagonal`: the resolution of the diagonal by
  the exterior powers of `pr₁^*K ⊗ (pr₂^*L)^∨`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.ModuleSectionExtension (resR)
open DCAG.AlgebraicGeometry.SectionsBaseChange
open DCAG.AlgebraicGeometry.ReflexiveModules DCAG.ProjectiveFromSections DCAG.RelativeProj

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

noncomputable section

namespace AlgebraicGeometry

/-- Pulling a function back along `q` and then along a section `δ` of `q` restricts it. -/
theorem app_appLE_of_comp_eq_id {X Y : Scheme.{u}} {δ : X ⟶ Y} {q : Y ⟶ X} (h : δ ≫ q = 𝟙 X)
    {U : X.Opens} {W : Y.Opens} (hW : W ≤ q ⁻¹ᵁ U) (hU : δ ⁻¹ᵁ W ≤ U) (a : Γ(X, U)) :
    δ.app W (q.appLE U W hW a) = resR hU a := by
  have key : ∀ (g : X ⟶ X) (_ : g = 𝟙 X) (e : δ ⁻¹ᵁ W ≤ g ⁻¹ᵁ U),
      g.appLE U (δ ⁻¹ᵁ W) e = X.presheaf.map (homOfLE hU).op := by
    rintro _ rfl e
    exact (congrArg (· ≫ _) (Scheme.Hom.id_app _)).trans (Category.id_comp _)
  rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, key _ h]

/-- A morphism `F ⟶ f_*M` evaluated at `x - r y`, restricted to an open of the source of `f`. -/
theorem resM_app_sub_smul {X Y : Scheme.{u}} (f : Y ⟶ X) {F : X.Modules} {M : Y.Modules}
    (g : F ⟶ (Scheme.Modules.pushforward f).obj M) {U : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ U)
    (x y : Γ(F, U)) (r : Γ(X, U)) :
    resM (L := M) h (g.app U (x - r • y)) =
      resM (L := M) h (g.app U x) - f.appLE U W h r • resM (L := M) h (g.app U y) := by
  have h₁ : g.app U (x - r • y) = g.app U x - r • g.app U y :=
    (map_sub (g.app U).hom x (r • y)).trans
      (congrArg (g.app U x - ·) (Scheme.Modules.Hom.app_smul g r y))
  refine (congrArg (resM (L := M) h) h₁).trans ?_
  refine (map_sub (M.presheaf.map (homOfLE h).op).hom _ _).trans ?_
  exact congrArg (resM (L := M) h (g.app U x) - ·) (resM_smul (L := M) h (f.app U r) (g.app U y))

variable {S X : Scheme.{u}} (p : X ⟶ S) {L : X.Modules} {n : ℕ} (s : Fin (n + 1) → Γ(L, ⊤))

/-- The morphism `𝒪_X^{n+1} ⟶ pr₁_* pr₂^*L` sending the basis to the sections `pr₂^*s_l`. -/
def coordinateHomPushforward : freeModule (T := X) (ULift.{u} (Fin (n + 1))) ⟶
    (Scheme.Modules.pushforward (pullback.fst p p)).obj
      ((Scheme.Modules.pullback (pullback.snd p p)).obj L) :=
  freeHomOfBasis _ fun l ↦ pullbackUnitSections (pullback.snd p p) L ⊤ (s l.down)

/-- The composite `pr₁^*K ⟶ 𝒪^{n+1} ⟶ pr₂^*L` on `X ×_S X`, for the kernel `K` of the morphism
`𝒪_X^{n+1} ⟶ L` defined by sections of `L`. -/
def diagonalHom : (Scheme.Modules.pullback (pullback.fst p p)).obj (coordinateKernel s) ⟶
    (Scheme.Modules.pullback (pullback.snd p p)).obj L :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst p p)).homEquiv _ _).symm
    (coordinateKernelι s ≫ coordinateHomPushforward p s)

/-- The morphism `pr₁^*K ⟶ pr₂^*L` sends the inverse image `pr₁^*m` of a section `m` of `K` over `U`
to the image of `m`, seen in `𝒪_X^{n+1}`, under the morphism `𝒪_X^{n+1} ⟶ pr₁_* pr₂^*L` defined by
the sections `pr₂^*s_l`. -/
theorem diagonalHom_app_pullbackUnitSections (U : X.Opens) (m : Γ(coordinateKernel s, U)) :
    (diagonalHom p s).app (pullback.fst p p ⁻¹ᵁ U)
        (pullbackUnitSections (pullback.fst p p) (coordinateKernel s) U m) =
      (coordinateHomPushforward p s).app U ((coordinateKernelι s).app U m) := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst p p)).homEquiv_unit
    (f := diagonalHom p s)
  rw [diagonalHom, Equiv.apply_symm_apply] at h
  exact (congrArg (fun f ↦ Scheme.Modules.Hom.app f U m) h).symm

/-- The section `pr₂^*s_l` of `pr₂^*L` over an open of `X ×_S X`. -/
def secondSection (W : (pullback p p).Opens) (l : Fin (n + 1)) :
    Γ((Scheme.Modules.pullback (pullback.snd p p)).obj L, W) :=
  resT W (pullbackUnitSections (pullback.snd p p) L ⊤ (s l))

/-- The morphism `𝒪_X^{n+1} ⟶ pr₁_* pr₂^*L` sends the basis section `e_l` over `U` to the section
`pr₂^*s_l`; here its value is restricted to an open `W` of `X ×_S X` contained in the inverse image
of `U`. -/
theorem resM_coordinateHomPushforward_app {U : X.Opens} {W : (pullback p p).Opens}
    (h : W ≤ pullback.fst p p ⁻¹ᵁ U) (l : Fin (n + 1)) :
    resM (L := (Scheme.Modules.pullback (pullback.snd p p)).obj L) h
      ((coordinateHomPushforward p s).app U (coordinateBasisSection U l)) = secondSection p s W l :=
  (congrArg (resM (L := (Scheme.Modules.pullback (pullback.snd p p)).obj L) h)
    (freeHomOfBasis_app_coordinateBasisSection _ U l)).trans
      (resM_resT (L := (Scheme.Modules.pullback (pullback.snd p p)).obj L) h _)

variable [DCAG.Ample.IsInvertibleModule X L]

/-- `pr₂^*s_l = pr₂^*(s_l / s_j) pr₂^*s_j` where `pr₂^*s_j` does not vanish. -/
theorem appLE_ratio_smul_secondSection {W : (pullback p p).Opens} (j l : Fin (n + 1))
    (h : W ≤ pullback.snd p p ⁻¹ᵁ nvCover s j) :
    (pullback.snd p p).appLE (nvCover s j) W h (ratio s j l) • secondSection p s W j =
      secondSection p s W l := by
  have h₁ (l : Fin (n + 1)) : secondSection p s W l = resM h
      (pullbackUnitSections (pullback.snd p p) L (nvCover s j) (resT (nvCover s j) (s l))) := by
    refine Eq.trans ?_ (congrArg (resM h)
      (pullbackUnitSections_naturality (pullback.snd p p) L le_top (s l))).symm
    exact (resM_resT h _).symm
  rw [h₁, h₁, ← ratio_smul s j l, pullbackUnitSections_smul, resM_smul, Scheme.Hom.appLE,
    CommRingCat.comp_apply]

/-- The section of `pr₁^*K` over an open of `X ×_S X` defined by `e_l - (s_l / s_i) e_i`. -/
def firstKernelSection {W : (pullback p p).Opens} (i l : Fin (n + 1))
    (h : W ≤ pullback.fst p p ⁻¹ᵁ nvCover s i) :
    Γ((Scheme.Modules.pullback (pullback.fst p p)).obj (coordinateKernel s), W) :=
  resM h (pullbackUnitSections (pullback.fst p p) (coordinateKernel s) (nvCover s i)
    (coordinateKernelSection s i l))

/-- The function `pr₂^*(s_l / s_j) - pr₁^*(s_l / s_i) pr₂^*(s_i / s_j)` on an open of
`X ×_S X`. -/
def diagonalFunction {W : (pullback p p).Opens} (i j l : Fin (n + 1))
    (h₁ : W ≤ pullback.fst p p ⁻¹ᵁ nvCover s i) (h₂ : W ≤ pullback.snd p p ⁻¹ᵁ nvCover s j) :
    Γ(pullback p p, W) :=
  (pullback.snd p p).appLE (nvCover s j) W h₂ (ratio s j l) -
    (pullback.fst p p).appLE (nvCover s i) W h₁ (ratio s i l) *
      (pullback.snd p p).appLE (nvCover s j) W h₂ (ratio s j i)

private theorem presheaf_map_diagonalFunction {W W' : (pullback p p).Opens} (h : W' ≤ W)
    (i j l : Fin (n + 1)) (h₁ : W ≤ pullback.fst p p ⁻¹ᵁ nvCover s i)
    (h₂ : W ≤ pullback.snd p p ⁻¹ᵁ nvCover s j) :
    (pullback p p).presheaf.map (homOfLE h).op (diagonalFunction p s i j l h₁ h₂) =
      diagonalFunction p s i j l (h.trans h₁) (h.trans h₂) := by
  simp only [diagonalFunction, map_sub, map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

/-- Over an open `W` of `X ×_S X` on which `pr₁^*s_i` and `pr₂^*s_j` do not vanish, the morphism
`pr₁^*K ⟶ pr₂^*L` sends the section defined by `e_l - (s_l / s_i) e_i` to the multiple of `pr₂^*s_j`
by the function `pr₂^*(s_l / s_j) - pr₁^*(s_l / s_i) pr₂^*(s_i / s_j)`. -/
theorem diagonalHom_app_firstKernelSection {W : (pullback p p).Opens} (i j l : Fin (n + 1))
    (h₁ : W ≤ pullback.fst p p ⁻¹ᵁ nvCover s i) (h₂ : W ≤ pullback.snd p p ⁻¹ᵁ nvCover s j) :
    (diagonalHom p s).app W (firstKernelSection p s i l h₁) =
      diagonalFunction p s i j l h₁ h₂ • secondSection p s W j := by
  have h := congrArg (resM (L := (Scheme.Modules.pullback (pullback.snd p p)).obj L) h₁)
    ((diagonalHom_app_pullbackUnitSections p s _ _).trans
      (congrArg _ (coordinateKernelι_app_coordinateKernelSection s i l)))
  refine (PresheafOfModules.naturality_apply (diagonalHom p s).val (homOfLE h₁).op _).trans
    (h.trans ((resM_app_sub_smul (pullback.fst p p) (coordinateHomPushforward p s) h₁ _ _
      (ratio s i l)).trans ?_))
  rw [resM_coordinateHomPushforward_app, resM_coordinateHomPushforward_app,
    ← appLE_ratio_smul_secondSection p s j l h₂, ← appLE_ratio_smul_secondSection p s j i h₂,
    smul_smul, ← sub_smul]
  rfl

/-- The germs of the sections `pr₁^*(e_l - (s_l / s_i) e_i)`, `l ≠ i`, form a basis of the stalk of
`pr₁^*K` at a point where `pr₁^*s_i` does not vanish. -/
theorem exists_basis_stalk_firstKernelSection {W : (pullback p p).Opens} (i : Fin (n + 1))
    (h : W ≤ pullback.fst p p ⁻¹ᵁ nvCover s i) {y : ↑(pullback p p)} (hy : y ∈ W) :
    ∃ b : Module.Basis (Fin n) ((pullback p p).presheaf.stalk y)
        (((Scheme.Modules.pullback (pullback.fst p p)).obj (coordinateKernel s)).presheaf.stalk y),
      ∀ j, b j = ((Scheme.Modules.pullback (pullback.fst p p)).obj
        (coordinateKernel s)).presheaf.germ W y hy
          (firstKernelSection p s i (i.succAbove j) h) := by
  obtain ⟨b, hb⟩ := exists_basis_stalk_coordinateKernel s i (x := (pullback.fst p p).base y) (h hy)
  obtain ⟨b', hb'⟩ := DCAG.ProjectiveCompletion.exists_basis_pullbackStalk (pullback.fst p p)
    (coordinateKernel s) y b
  refine ⟨b', fun j ↦ (hb' j).trans ((congrArg _ (hb j)).trans ?_)⟩
  refine (DCAG.Divisors.pullbackStalk_germ (pullback.fst p p) (coordinateKernel s) y _ (h hy)
    (coordinateKernelSection s i (i.succAbove j))).trans ?_
  exact (TopCat.Presheaf.germ_res_apply _ (homOfLE h) y hy _).symm

/-- The germ of `pr₂^*s_j` is a basis of the stalk of `pr₂^*L` at a point where it does not
vanish. -/
theorem isStalkBasis_secondSection {W : (pullback p p).Opens} (j : Fin (n + 1))
    (h : W ≤ pullback.snd p p ⁻¹ᵁ nvCover s j) {y : ↑(pullback p p)} (hy : y ∈ W) :
    DCAG.Divisors.IsStalkBasis ((Scheme.Modules.pullback (pullback.snd p p)).obj L) y
      (((Scheme.Modules.pullback (pullback.snd p p)).obj L).presheaf.germ W y hy
        (secondSection p s W j)) := by
  have h₁ := DCAG.Chow.isStalkBasis_pullbackUnit (pullback.snd p p) L (V := ⊤) (z := y) trivial
    (s j) (DCAG.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L (s j) (h hy))
  convert h₁ using 1
  exact TopCat.Presheaf.germ_res_apply _ (homOfLE le_top) y hy _

/-- The functions `pr₂^*(s_l / s_j) - pr₁^*(s_l / s_i) pr₂^*(s_i / s_j)` vanish on the diagonal. -/
theorem diagonal_app_diagonalFunction {W : (pullback p p).Opens} (i j l : Fin (n + 1))
    (h₁ : W ≤ pullback.fst p p ⁻¹ᵁ nvCover s i) (h₂ : W ≤ pullback.snd p p ⁻¹ᵁ nvCover s j) :
    (pullback.diagonal p).app W (diagonalFunction p s i j l h₁ h₂) = 0 := by
  have k₁ : pullback.diagonal p ⁻¹ᵁ W ≤ nvCover s i := by
    refine ((pullback.diagonal p).preimage_mono h₁).trans (le_of_eq ?_)
    rw [← Scheme.Hom.comp_preimage, pullback.diagonal_fst, Scheme.Hom.id_preimage]
  have k₂ : pullback.diagonal p ⁻¹ᵁ W ≤ nvCover s j := by
    refine ((pullback.diagonal p).preimage_mono h₂).trans (le_of_eq ?_)
    rw [← Scheme.Hom.comp_preimage, pullback.diagonal_snd, Scheme.Hom.id_preimage]
  have e₁ (a : Γ(X, nvCover s i)) : (pullback.diagonal p).app W
      ((pullback.fst p p).appLE (nvCover s i) W h₁ a) = resR k₁ a :=
    app_appLE_of_comp_eq_id (pullback.diagonal_fst p) h₁ k₁ a
  have e₂ (a : Γ(X, nvCover s j)) : (pullback.diagonal p).app W
      ((pullback.snd p p).appLE (nvCover s j) W h₂ a) = resR k₂ a :=
    app_appLE_of_comp_eq_id (pullback.diagonal_snd p) h₂ k₂ a
  rw [diagonalFunction, map_sub, map_mul, e₁, e₂, e₂, ratio_cocycle s k₂ k₁ l, mul_comm, sub_self]

/-- At a point where `pr₂^*s_i` vanishes, the function `1 - pr₁^*(s_l / s_i) pr₂^*(s_i / s_l)` is
invertible. -/
theorem mem_basicOpen_diagonalFunction {W : (pullback p p).Opens} {i l : Fin (n + 1)}
    (h₁ : W ≤ pullback.fst p p ⁻¹ᵁ nvCover s i) (h₂ : W ≤ pullback.snd p p ⁻¹ᵁ nvCover s l)
    {y : ↑(pullback p p)} (hy : y ∈ W) (hi : (pullback.snd p p).base y ∉ nvCover s i) :
    y ∈ (pullback p p).basicOpen (diagonalFunction p s i l l h₁ h₂) := by
  rw [Scheme.mem_basicOpen _ _ y hy]
  let a := (pullback.fst p p).appLE (nvCover s i) W h₁ (ratio s i l)
  let c := (pullback.snd p p).appLE (nvCover s l) W h₂ (ratio s l i)
  have hf : diagonalFunction p s i l l h₁ h₂ = 1 - a * c := by
    simp only [diagonalFunction, ratio_self, map_one, a, c]
  rw [hf, map_sub, map_one]
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left fun h ↦ hi ?_
  rw [map_mul] at h
  have hc : y ∈ (pullback p p).basicOpen c :=
    ((pullback p p).mem_basicOpen c y hy).2 (isUnit_of_mul_isUnit_right h)
  rw [Scheme.basicOpen_appLE] at hc
  exact basicOpen_ratio_le s i l hc.2

/-- A point of `U_i ×_S U_l` outside `U_i ×_S U_i` has an affine open neighbourhood on which one of
the functions defining the diagonal is invertible. -/
theorem exists_isAffineOpen_isUnit_diagonalFunction [IsAffine S] {i l : Fin (n + 1)}
    (haffi : IsAffineOpen (nvCover s i)) (haffl : IsAffineOpen (nvCover s l))
    {y : ↑(pullback p p)} (hi : (pullback.fst p p).base y ∈ nvCover s i)
    (hl : (pullback.snd p p).base y ∈ nvCover s l)
    (hi' : (pullback.snd p p).base y ∉ nvCover s i) :
    ∃ (W : (pullback p p).Opens) (h₁ : W ≤ pullback.fst p p ⁻¹ᵁ nvCover s i)
      (h₂ : W ≤ pullback.snd p p ⁻¹ᵁ nvCover s l),
      IsAffineOpen W ∧ y ∈ W ∧ IsUnit (diagonalFunction p s i l l h₁ h₂) := by
  let W₀ := pullback.fst p p ⁻¹ᵁ nvCover s i ⊓ pullback.snd p p ⁻¹ᵁ nvCover s l
  let f₀ := diagonalFunction p s i l l (W := W₀) inf_le_left inf_le_right
  have hW : (pullback p p).basicOpen f₀ ≤ W₀ := (pullback p p).basicOpen_le f₀
  have hW₀ : IsAffineOpen W₀ := isAffineOpen_of_isPullback (IsPullback.of_hasPullback p p)
    (isAffineOpen_top S) haffi haffl le_top le_top rfl
  refine ⟨(pullback p p).basicOpen f₀, hW.trans inf_le_left, hW.trans inf_le_right,
    hW₀.basicOpen f₀, mem_basicOpen_diagonalFunction p s _ _ (W := W₀) ⟨hi, hl⟩ hi', ?_⟩
  rw [← presheaf_map_diagonalFunction p s hW]
  exact RingedSpace.isUnit_res_basicOpen _ f₀

variable [IsAffine S] (haff : ∀ i, IsAffineOpen (nvCover s i))
  (e : ∀ i, MvPolynomial (Fin n) Γ(S, ⊤) ≃+* Γ(X, nvCover s i))
  (hC : ∀ i c, e i (MvPolynomial.C c) = p.appLE ⊤ (nvCover s i) le_top c)
  (hX : ∀ i j, e i (MvPolynomial.X j) = ratio s i (i.succAbove j))

include haff e hC hX

/-- Over `U_i ×_S U_i`, where `U_i` is the open on which `s_i` does not vanish, the functions
`pr₂^*(s_l / s_i) - pr₁^*(s_l / s_i)`, `l ≠ i`, generate the ideal of the diagonal and form a
Koszul-regular sequence. -/
theorem ker_diagonal_app_eq_span_and_isKoszulRegular (i : Fin (n + 1)) :
    RingHom.ker ((pullback.diagonal p).app
        (pullback.fst p p ⁻¹ᵁ nvCover s i ⊓ pullback.snd p p ⁻¹ᵁ nvCover s i)).hom =
      Ideal.span (Set.range fun j ↦
        diagonalFunction p s i i (i.succAbove j) inf_le_left inf_le_right) ∧
    Koszul.IsKoszulRegular fun j ↦
      diagonalFunction p s i i (i.succAbove j) inf_le_left inf_le_right := by
  set W := pullback.fst p p ⁻¹ᵁ nvCover s i ⊓ pullback.snd p p ⁻¹ᵁ nvCover s i
  have hpush := isPushout_appLE_of_isPullback_inter (IsPullback.of_hasPullback p p)
    (isAffineOpen_top S) (haff i) (haff i) le_top le_top (U' := W) rfl inf_le_left inf_le_right
  have hf : (fun j ↦ diagonalFunction p s i i (i.succAbove j) inf_le_left inf_le_right) =
      fun j ↦ ((pullback.snd p p).appLE (nvCover s i) W inf_le_right).hom
        (ratio s i (i.succAbove j)) -
          ((pullback.fst p p).appLE (nvCover s i) W inf_le_left).hom
            (ratio s i (i.succAbove j)) := funext fun j ↦ by
    rw [diagonalFunction, ratio_self, map_one, mul_one]
  rw [hf]
  refine ⟨?_, CommRingCat.isKoszulRegular_sub_of_isPushout hpush (e i) (hC i) (hX i)⟩
  have hU : nvCover s i = pullback.diagonal p ⁻¹ᵁ W := by
    change _ = pullback.diagonal p ⁻¹ᵁ (pullback.fst p p ⁻¹ᵁ nvCover s i) ⊓
      pullback.diagonal p ⁻¹ᵁ (pullback.snd p p ⁻¹ᵁ nvCover s i)
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_fst,
      pullback.diagonal_snd]
    exact (inf_idem _).symm
  have key : ∀ (V : X.Opens) (h : V = pullback.diagonal p ⁻¹ᵁ W),
      RingHom.ker ((pullback.diagonal p).app W).hom =
        RingHom.ker ((pullback.diagonal p).appLE W V h.le).hom := by
    rintro _ rfl
    rw [Scheme.Hom.app_eq_appLE]
  rw [key _ hU]
  refine CommRingCat.ker_eq_span_sub_of_isPushout hpush (e i) (hC i) (hX i) ?_ ?_
  · simp only [Scheme.Hom.appLE_comp_appLE, pullback.diagonal_fst,
      DCAG.DiagonalConormal.id_appLE _ _ _ le_rfl]
    exact X.presheaf.map_id _
  · simp only [Scheme.Hom.appLE_comp_appLE, pullback.diagonal_snd,
      DCAG.DiagonalConormal.id_appLE _ _ _ le_rfl]
    exact X.presheaf.map_id _

/-- **The Koszul resolution of the diagonal.** Let `p : X ⟶ S` be a separated morphism to an affine
scheme, `L` an invertible module on `X` generated by `s₀, …, sₙ`, and suppose that the open where
`s_i` does not vanish is affine space over `S` with the coordinates `s_l / s_i`, `l ≠ i`. Let `K` be
the kernel of the morphism `𝒪_X^{n+1} ⟶ L` defined by the sections. Then the structure sheaf of the
diagonal of `X ×_S X` is resolved by the exterior powers of `pr₁^*K ⊗ (pr₂^*L)^∨`. -/
theorem nonempty_exteriorPowerResolution_diagonal [IsSeparated p] (hs : GeneratesStalks s) :
    Nonempty (DCAG.Chow.ExteriorPowerResolution
      ((DerivedCategory.singleFunctor (pullback p p).Modules 0).obj
        ((Scheme.Modules.pushforward (pullback.diagonal p)).obj
          (SheafOfModules.unit X.ringCatSheaf)))
      (((DCAG.SheafOfModules.Tensor.sheafTensor (pullback p p).sheaf).obj
        ((Scheme.Modules.pullback (pullback.fst p p)).obj (coordinateKernel s))).obj
          (dualSheaf ((Scheme.Modules.pullback (pullback.snd p p)).obj L)))) := by
  have hL : DCAG.Ample.IsInvertibleModule (pullback p p)
      ((Scheme.Modules.pullback (pullback.snd p p)).obj L) := inferInstance
  refine nonempty_exteriorPowerResolution_pairing (pullback.diagonal p) (diagonalHom p s) n
    fun y ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs ((pullback.fst p p).base y)
  by_cases hi' : (pullback.snd p p).base y ∈ nvCover s i
  · -- A point of `U_i ×_S U_i`.
    let W := pullback.fst p p ⁻¹ᵁ nvCover s i ⊓ pullback.snd p p ⁻¹ᵁ nvCover s i
    have hy : y ∈ W := ⟨hi, hi'⟩
    obtain ⟨b, hb⟩ := exists_basis_stalk_firstKernelSection p s i (W := W) inf_le_left hy
    obtain ⟨hker, hreg⟩ := ker_diagonal_app_eq_span_and_isKoszulRegular p s haff e hC hX i
    exact ⟨W, isAffineOpen_of_isPullback (IsPullback.of_hasPullback p p) (isAffineOpen_top S)
      (haff i) (haff i) le_top le_top rfl, hy, _, b, secondSection p s W i, _, hb,
      isStalkBasis_secondSection p s i inf_le_right hy,
      fun j ↦ diagonalHom_app_firstKernelSection p s i i _ inf_le_left inf_le_right, hker,
      Or.inr hreg⟩
  · -- A point of `U_i ×_S U_j` outside `U_i ×_S U_i`: one of the functions is invertible.
    obtain ⟨j, hj⟩ := exists_mem_nvCover_of_generatesStalks s hs ((pullback.snd p p).base y)
    obtain ⟨j', rfl⟩ : ∃ j', i.succAbove j' = j :=
      Fin.exists_succAbove_eq (by rintro rfl; exact hi' hj)
    obtain ⟨W, h₁, h₂, hW, hy, hunit⟩ :=
      exists_isAffineOpen_isUnit_diagonalFunction p s (haff i) (haff _) hi hj hi'
    obtain ⟨b, hb⟩ := exists_basis_stalk_firstKernelSection p s i h₁ hy
    have hmem := diagonal_app_diagonalFunction p s i (i.succAbove j') (h₁ := h₁) (h₂ := h₂)
    refine ⟨W, hW, hy, _, b, secondSection p s W (i.succAbove j'), _, hb,
      isStalkBasis_secondSection p s _ h₂ hy,
      fun l ↦ diagonalHom_app_firstKernelSection p s i (i.succAbove j') _ h₁ h₂, ?_,
      Or.inl ⟨j', hunit⟩⟩
    exact (Ideal.eq_top_of_isUnit_mem _ (hmem _) hunit).trans
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self j')) hunit).symm

end AlgebraicGeometry
