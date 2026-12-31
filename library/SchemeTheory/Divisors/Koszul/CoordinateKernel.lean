/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.BasisOfKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleTrivialization
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.StalkFiniteType.RingCatStalk
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.FreeModuleOfSectionsBasis
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.PropertiesOfSchemes.EnriquesSeveriZariski.Multiplication
public import SchemeTheory.PropertiesOfSchemes.SubmoduleOpen

/-!
# The kernel of the map defined by sections of an invertible module

Let `L` be an invertible module on a scheme `X` and `s₀, …, sₙ` global sections of `L`. They define
a morphism `𝒪_X^{n+1} ⟶ L`, whose kernel is called `Ω(1)` for the coordinates of a projective
space. On the open where `s_i` does not vanish, the sections `e_l - (s_l / s_i) e_i` with `l ≠ i`
of the kernel are a basis of it.

## Main definitions

* `AlgebraicGeometry.coordinateHom`: the morphism `𝒪_X^{n+1} ⟶ L`.
* `AlgebraicGeometry.coordinateKernel`: its kernel.
* `AlgebraicGeometry.coordinateKernelSection`: the sections above.

## Main results

* `AlgebraicGeometry.exists_basis_stalk_coordinateKernel`: their germs form a basis of the stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Algebraization DCAG.ProjectiveFromSections DCAG.RelativeProj

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

noncomputable section

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {L : X.Modules} {n : ℕ} (s : Fin (n + 1) → Γ(L, ⊤))

/-- The morphism `𝒪_X^{n+1} ⟶ L` sending the basis to the sections `s₀, …, sₙ`.  An abbreviation, so
that the kernel of a morphism of modules exists for it. -/
abbrev coordinateHom : freeModule (T := X) (ULift.{u} (Fin (n + 1))) ⟶ L :=
  freeHomOfBasis L fun l ↦ s l.down

/-- The kernel of the morphism `𝒪_X^{n+1} ⟶ L` defined by the sections `s₀, …, sₙ`. -/
def coordinateKernel : X.Modules := (kernelSubmodule (coordinateHom s)).toSheafOfModules

/-- The inclusion of the kernel into `𝒪_X^{n+1}`. -/
def coordinateKernelι : coordinateKernel s ⟶ freeModule (T := X) (ULift.{u} (Fin (n + 1))) :=
  (kernelSubmodule (coordinateHom s)).ι

instance instMonoCoordinateKernelι : Mono (coordinateKernelι s) :=
  (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map <|
    inferInstanceAs (Mono (kernelSubmodule (coordinateHom s)).toSubmodule.ι)

/-- The basis section `e_l` of `𝒪_X^{n+1}` over an open. -/
def coordinateBasisSection (U : X.Opens) (l : Fin (n + 1)) :
    Γ(freeModule (T := X) (ULift.{u} (Fin (n + 1))), U) :=
  resT U (freeBasisSection ⟨l⟩)

/-- A morphism out of `𝒪_X^{n+1}` sends `e_l` to the corresponding section. -/
theorem freeHomOfBasis_app_coordinateBasisSection {G : X.Modules}
    (b : ULift.{u} (Fin (n + 1)) → Γ(G, ⊤)) (U : X.Opens) (l : Fin (n + 1)) :
    (freeHomOfBasis G b).app U (coordinateBasisSection U l) = resT U (b ⟨l⟩) := by
  have h := freeHomOfBasis_app_freeBasisSection G b ⟨l⟩
  refine Eq.trans ?_ (congrArg (resT U) h)
  exact PresheafOfModules.naturality_apply (freeHomOfBasis G b).val
    (homOfLE (le_top : U ≤ ⊤)).op (freeBasisSection ⟨l⟩)

/-- Over an open `U` the morphism `𝒪_X^{n+1} ⟶ L` sends the basis section `e_l` to the restriction
of `s_l`. -/
theorem coordinateHom_app_basisSection (U : X.Opens) (l : Fin (n + 1)) :
    (coordinateHom s).app U (coordinateBasisSection U l) = resT U (s l) :=
  freeHomOfBasis_app_coordinateBasisSection _ U l

/-- The morphism `𝒪_X^{n+1} ⟶ L` is zero on the sections of its kernel. -/
theorem coordinateHom_app_coordinateKernelι (U : X.Opens) (m : Γ(coordinateKernel s, U)) :
    (coordinateHom s).app U ((coordinateKernelι s).app U m) = 0 :=
  (mem_kernelSubmodule_iff (coordinateHom s) U _).1 m.2

variable [DCAG.Ample.IsInvertibleModule X L]

/-- Where `s_i / s_j` is invertible, `s_i` does not vanish. -/
theorem basicOpen_ratio_le (i j : Fin (n + 1)) : X.basicOpen (ratio s j i) ≤ nvCover s i := by
  intro x hx
  have hxj : x ∈ nvCover s j := X.basicOpen_le _ hx
  have hu : IsUnit (X.presheaf.germ _ x hxj (ratio s j i)) := (X.mem_basicOpen _ x hxj).1 hx
  have hj := (DCAG.NonvanishingOpen.mem_nonvanishingOpen X L (s j) x).1 hxj
  refine (DCAG.NonvanishingOpen.mem_nonvanishingOpen X L (s i) x).2 ?_
  rw [DCAG.Ample.mem_nonvanishingLocus_iff] at hj ⊢
  have h : (L.presheaf.Γgerm x).hom (s i) =
      X.presheaf.germ _ x hxj (ratio s j i) • (L.presheaf.Γgerm x).hom (s j) := by
    have h₁ := congrArg (L.presheaf.germ (nvCover s j) x hxj) (ratio_smul s j i)
    refine ((L.presheaf.germ_res_apply (homOfLE le_top) x hxj (s i)).symm.trans h₁.symm).trans ?_
    refine (PresheafOfModules.germ_smul _ x _ hxj _ _).trans ?_
    exact congrArg (fun z ↦ X.presheaf.germ _ x hxj (ratio s j i) • z)
      (L.presheaf.germ_res_apply (homOfLE le_top) x hxj (s j))
  rw [h, DCAG.ModuleStalk.smul_mem_maximalSmul_iff, not_or, not_not]
  exact ⟨hu, hj⟩

/-- The section `e_l - (s_l / s_i) e_i` of the kernel over the nonvanishing open of `s_i`. -/
def coordinateKernelSection (i l : Fin (n + 1)) : Γ(coordinateKernel s, nvCover s i) :=
  ⟨coordinateBasisSection (nvCover s i) l - ratio s i l • coordinateBasisSection (nvCover s i) i,
    (mem_kernelSubmodule_iff (coordinateHom s) _ _).2 (by
      refine (map_sub ((coordinateHom s).app (nvCover s i)).hom _ _).trans (sub_eq_zero.2 ?_)
      refine (coordinateHom_app_basisSection s _ l).trans ((ratio_smul s i l).symm.trans ?_)
      refine (congrArg (ratio s i l • ·) (coordinateHom_app_basisSection s _ i).symm).trans ?_
      exact (map_smul ((coordinateHom s).val.app (op (nvCover s i))).hom _ _).symm)⟩

/-- The section `coordinateKernelSection s i l` of the kernel is, in `𝒪_X^{n+1}`, the section
`e_l - (s_l / s_i) e_i` over the nonvanishing open of `s_i`. -/
theorem coordinateKernelι_app_coordinateKernelSection (i l : Fin (n + 1)) :
    (coordinateKernelι s).app (nvCover s i) (coordinateKernelSection s i l) =
      coordinateBasisSection (nvCover s i) l -
        ratio s i l • coordinateBasisSection (nvCover s i) i :=
  rfl

/-- The germs of the sections `e_l` form a basis of each stalk of `𝒪_X^{n+1}`. -/
theorem exists_basis_stalk_freeModule (x : X) :
    ∃ b : Module.Basis (Fin (n + 1)) (X.presheaf.stalk x)
        ((freeModule (T := X) (ULift.{u} (Fin (n + 1)))).presheaf.stalk x),
      ∀ (l : Fin (n + 1)) (U : X.Opens) (hx : x ∈ U),
        b l = (freeModule (T := X) (ULift.{u} (Fin (n + 1)))).presheaf.germ U x hx
          (coordinateBasisSection U l) := by
  let F := freeModule (T := X) (ULift.{u} (Fin (n + 1)))
  have : IsIso (F.freeHomEquiv.symm (F.freeHomEquiv (𝟙 F))) :=
    (F.freeHomEquiv.symm_apply_apply (𝟙 F)).symm ▸ inferInstanceAs (IsIso (𝟙 F))
  obtain ⟨b, hb⟩ := exists_stalkBasis_of_isIso_freeHom X.ringCatSheaf F (F.freeHomEquiv (𝟙 F)) x
  let b₀ : Module.Basis (ULift.{u} (Fin (n + 1)))
      (ToType (TopCat.Presheaf.stalk X.ringCatSheaf.obj x))
      (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) := b
  let b' : Module.Basis (ULift.{u} (Fin (n + 1))) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    b₀.mapCoeffs (DCAG.StalkFiniteType.ringCatStalkRingEquiv x)
      (SemilinearStalk.comm_smul_eq X.presheaf x F.val)
  refine ⟨b'.reindex Equiv.ulift, fun l U hx ↦ ?_⟩
  have h : F.freeHomEquiv (𝟙 F) ⟨l⟩ = F.unitHomEquiv (SheafOfModules.ιFree ⟨l⟩ ≫ 𝟙 F) :=
    (Equiv.symm_apply_eq _).1 (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply _ _)
  have h' : (F.freeHomEquiv (𝟙 F) ⟨l⟩).eval (op ⊤) = freeBasisSection (T := X) ⟨l⟩ :=
    congrArg (fun z ↦ z.eval (op ⊤))
      (h.trans (congrArg F.unitHomEquiv (Category.comp_id (SheafOfModules.ιFree _))))
  have hb' : b' ⟨l⟩ = b₀ ⟨l⟩ := b₀.mapCoeffs_apply _ _ _
  refine (b'.reindex_apply _ l).trans (hb'.trans ((hb ⟨l⟩).trans ?_))
  refine (congrArg _ h').trans ?_
  exact (F.presheaf.germ_res_apply (homOfLE le_top) x hx (freeBasisSection ⟨l⟩)).symm

/-- **A basis of the kernel at a point.** At a point where `s_i` does not vanish, the germs of the
sections `e_l - (s_l / s_i) e_i` with `l ≠ i` form a basis of the stalk of the kernel of the
morphism `𝒪_X^{n+1} ⟶ L` defined by `s₀, …, sₙ`. -/
theorem exists_basis_stalk_coordinateKernel (i : Fin (n + 1)) {x : X} (hx : x ∈ nvCover s i) :
    ∃ b : Module.Basis (Fin n) (X.presheaf.stalk x) ((coordinateKernel s).presheaf.stalk x),
      ∀ j, b j = (coordinateKernel s).presheaf.germ (nvCover s i) x hx
        (coordinateKernelSection s i (i.succAbove j)) := by
  obtain ⟨b, hb⟩ := exists_basis_stalk_freeModule (n := n) x
  let φ := PresheafOfModules.stalkMapL x (coordinateHom s).val
  let ι := PresheafOfModules.stalkMapL x (coordinateKernelι s).val
  have hσ := DCAG.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L (s i) hx
  refine b.exists_basis_of_map_eq_sub φ ι ?_ ?_ (σ := (L.presheaf.Γgerm x).hom (s i))
    (fun r hr ↦ hσ.1 (hr.trans (zero_smul _ _).symm))
    (t := fun l ↦ X.presheaf.germ _ x hx (ratio s i l)) (i := i) ?_ (fun l ↦ ?_) _ fun j ↦ ?_
  · exact (SheafOfModules.mono_iff_injective_stalkMap (coordinateKernelι s)).1
      (instMonoCoordinateKernelι s) x
  · refine LinearMap.ext fun k ↦ ?_
    obtain ⟨U, hxU, m, rfl⟩ := (coordinateKernel s).presheaf.exists_germ_eq k
    have h := congrArg (L.presheaf.germ U x hxU) (coordinateHom_app_coordinateKernelι s U m)
    rw [map_zero] at h
    refine (congrArg φ (PresheafOfModules.stalkMapL_germ x (coordinateKernelι s).val U hxU m)).trans
      ((PresheafOfModules.stalkMapL_germ x (coordinateHom s).val U hxU _).trans h)
  · rw [ratio_self, map_one]
  · rw [hb l _ hx]
    refine (PresheafOfModules.stalkMapL_germ x (coordinateHom s).val _ hx _).trans ?_
    have h := congrArg (L.presheaf.germ (nvCover s i) x hx)
      ((coordinateHom_app_basisSection s (nvCover s i) l).trans (ratio_smul s i l).symm)
    refine h.trans ((PresheafOfModules.germ_smul _ x _ hx _ _).trans ?_)
    exact congrArg (fun z ↦ X.presheaf.germ _ x hx (ratio s i l) • z)
      (L.presheaf.germ_res_apply (homOfLE le_top) x hx (s i))
  · refine (PresheafOfModules.stalkMapL_germ x (coordinateKernelι s).val _ hx _).trans ?_
    rw [hb _ _ hx, hb _ _ hx]
    refine (congrArg _ (coordinateKernelι_app_coordinateKernelSection s i _)).trans ?_
    refine (map_sub _ _ _).trans (congrArg _ ?_)
    exact PresheafOfModules.germ_smul _ x _ hx _ _

end AlgebraicGeometry
