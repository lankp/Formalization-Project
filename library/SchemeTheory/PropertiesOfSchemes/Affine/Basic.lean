/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Affine/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.GabberColimit.Basic

/-!
# Finitely many generators over a quasi-compact open of an affine open

## Main results

* `DCAG.AlgebraicGeometry.AffineFiniteTypeSections.finite_sections_le`: if a quasi-coherent module
  has finitely many generating sections near every point of an open `W`, then its sections over
  every affine open in `W` are a finite module.
* `DCAG.AlgebraicGeometry.AffineFiniteTypeSections.exists_finite_spanning_subset`: for a
  quasi-compact open `W` of an affine open `V`, finitely many sections over `V` generate the
  sections over every affine open in `W`, if these are finite modules. This is the affine case of
  [Stacks, Tag 01PF].

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SheafOfModules TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineFiniteTypeSections

open DCAG.AlgebraicGeometry.CoherentFinite
open DCAG.AlgebraicGeometry.GabberColimit
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

variable {X : Scheme.{u}}

/-- Functions on an affine open `U` whose basic opens cover `U` generate the unit ideal. -/
private theorem span_eq_top_of_forall_mem_basicOpen {U : X.Opens} (hU : IsAffineOpen U)
    (t : Set Γ(X, U)) (h : ∀ x ∈ U, ∃ g ∈ t, x ∈ X.basicOpen g) : Ideal.span t = ⊤ := by
  rw [← hU.self_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨g, hg, hxg⟩ := h x hx
  exact Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hxg⟩

/-- If a quasi-coherent module `F` has finitely many generating sections near every point of an open
`W`, then its sections over every affine open `U ≤ W` are a finite module. -/
theorem finite_sections_le (F : X.Modules) [F.IsQuasicoherent] {W : X.Opens}
    (hloc : ∀ x ∈ W, ∃ (Z : X.Opens) (_ : x ∈ Z) (σ : (F.restrict Z.ι).GeneratingSections),
      Finite σ.I)
    {U : X.Opens} (hU : IsAffineOpen U) (hUW : U ≤ W) :
    Module.Finite Γ(X, U) Γ(F, U) := by
  set t : Set Γ(X, U) := {g | Module.Finite Γ(X, X.basicOpen g) Γ(F, X.basicOpen g)} with ht
  have hspan : Ideal.span t = ⊤ := by
    refine span_eq_top_of_forall_mem_basicOpen hU t fun x hx ↦ ?_
    obtain ⟨Z, hxZ, σ, hσ⟩ := hloc x (hUW hx)
    obtain ⟨g, hgZ, hxg⟩ := hU.exists_basicOpen_le (⟨x, hxZ⟩ : Z) hx
    have hfin : Finite (generatingSectionsRestrictLE F hgZ σ).I := hσ
    exact ⟨g, @finite_sections_of_generatingSections _ F _ _ (hU.basicOpen g)
      (generatingSectionsRestrictLE F hgZ σ) hfin, hxg⟩
  let _ : ∀ g : t, Algebra Γ(X, U) Γ(X, X.basicOpen (g : Γ(X, U))) :=
    fun g ↦ algebraOfLE X (X.basicOpen_le (g : Γ(X, U)))
  let _ : ∀ g : t, IsLocalization.Away (g : Γ(X, U)) Γ(X, X.basicOpen (g : Γ(X, U))) :=
    fun _ ↦ hU.isLocalization_basicOpen _
  let _ : ∀ g : t, Module Γ(X, U) Γ(F, X.basicOpen (g : Γ(X, U))) :=
    fun g ↦ moduleOfLE F (X.basicOpen_le (g : Γ(X, U)))
  let _ : ∀ g : t, IsScalarTower Γ(X, U) Γ(X, X.basicOpen (g : Γ(X, U)))
      Γ(F, X.basicOpen (g : Γ(X, U))) :=
    fun g ↦ isScalarTowerOfLE F (X.basicOpen_le (g : Γ(X, U)))
  let _ : ∀ g : t, IsLocalizedModule.Away (g : Γ(X, U))
      (restrictₗ F (X.basicOpen_le (g : Γ(X, U)))) :=
    fun _ ↦ isLocalizedModule_restrictₗ F hU _ rfl _
  exact Module.Finite.of_localizationSpan' t hspan
    (fun g ↦ restrictₗ F (X.basicOpen_le (g : Γ(X, U)))) (fun g ↦ g.2)

/-- Restriction of a set of sections from `V` to `Z` and then to `Z'` is restriction from `V` to
`Z'`. -/
theorem image_res_res (F : X.Modules) {V Z Z' : X.Opens} (hZV : Z ≤ V) (hZ'Z : Z' ≤ Z)
    (A : Set Γ(F, V)) :
    F.presheaf.map (homOfLE hZ'Z).op '' (F.presheaf.map (homOfLE hZV).op '' A) =
      F.presheaf.map (homOfLE (hZ'Z.trans hZV)).op '' A := by
  rw [Set.image_image]
  exact Set.image_congr' fun x ↦ res_res F hZV hZ'Z x

/-- The linear restriction map of `F` is that of the underlying presheaf. -/
theorem restrictₗ_apply (F : X.Modules) {U V : X.Opens} (h : U ≤ V) (x : Γ(F, V)) :
    letI := moduleOfLE F h
    restrictₗ F h x = F.presheaf.map (homOfLE h).op x :=
  rfl

/-- Let `u` generate the unit ideal of an affine open `Z`. A section over `Z` lies in the span of
the restrictions of `B` if this holds over the basic open of every `c ∈ u`. -/
private theorem mem_span_restrict_of_forall_basicOpen (F : X.Modules) [F.IsQuasicoherent]
    {V Z : X.Opens} (hZ : IsAffineOpen Z) (hZV : Z ≤ V) (B : Set Γ(F, V)) (s : Γ(F, Z))
    (u : Set Γ(X, Z)) (hu : Ideal.span u = ⊤)
    (h : ∀ c ∈ u, F.presheaf.map (homOfLE (X.basicOpen_le c)).op s ∈
      Submodule.span Γ(X, X.basicOpen c)
        (F.presheaf.map (homOfLE ((X.basicOpen_le c).trans hZV)).op '' B)) :
    s ∈ Submodule.span Γ(X, Z) (F.presheaf.map (homOfLE hZV).op '' B) := by
  let _ : ∀ c : u, Algebra Γ(X, Z) Γ(X, X.basicOpen (c : Γ(X, Z))) :=
    fun c ↦ algebraOfLE X (X.basicOpen_le (c : Γ(X, Z)))
  let _ : ∀ c : u, IsLocalization.Away (c : Γ(X, Z)) Γ(X, X.basicOpen (c : Γ(X, Z))) :=
    fun _ ↦ hZ.isLocalization_basicOpen _
  let _ : ∀ c : u, Module Γ(X, Z) Γ(F, X.basicOpen (c : Γ(X, Z))) :=
    fun c ↦ moduleOfLE F (X.basicOpen_le (c : Γ(X, Z)))
  let _ : ∀ c : u, IsScalarTower Γ(X, Z) Γ(X, X.basicOpen (c : Γ(X, Z)))
      Γ(F, X.basicOpen (c : Γ(X, Z))) :=
    fun c ↦ isScalarTowerOfLE F (X.basicOpen_le (c : Γ(X, Z)))
  let _ : ∀ c : u, IsLocalizedModule.Away (c : Γ(X, Z))
      (restrictₗ F (X.basicOpen_le (c : Γ(X, Z)))) :=
    fun _ ↦ isLocalizedModule_restrictₗ F hZ _ rfl _
  refine Submodule.mem_of_isLocalized_span u hu
    (fun c ↦ Γ(F, X.basicOpen (c : Γ(X, Z))))
    (fun c ↦ restrictₗ F (X.basicOpen_le (c : Γ(X, Z)))) fun c ↦ ?_
  have key : Submodule.localized₀ (Submonoid.powers (c : Γ(X, Z)))
      (restrictₗ F (X.basicOpen_le (c : Γ(X, Z))))
        (Submodule.span Γ(X, Z) (F.presheaf.map (homOfLE hZV).op '' B)) =
      (Submodule.span Γ(X, X.basicOpen (c : Γ(X, Z)))
        (restrictₗ F (X.basicOpen_le (c : Γ(X, Z))) ''
          ((Submodule.span Γ(X, Z) (F.presheaf.map (homOfLE hZV).op '' B) :
            Submodule Γ(X, Z) Γ(F, Z)) : Set Γ(F, Z)))).restrictScalars Γ(X, Z) := by
    rw [← Submodule.restrictScalars_localized' Γ(X, X.basicOpen (c : Γ(X, Z))),
      Submodule.localized'_eq_span]
  rw [key, Submodule.restrictScalars_mem,
    Set.image_congr' fun x ↦ restrictₗ_apply F (X.basicOpen_le (c : Γ(X, Z))) x,
    span_image_span F (X.basicOpen_le (c : Γ(X, Z)))
      (F.presheaf.map (homOfLE hZV).op '' B),
    image_res_res F hZV (X.basicOpen_le (c : Γ(X, Z))) B]
  exact h c c.2

/-- If the restrictions of sections `A` of a quasi-coherent module span its sections over an affine
open `Z`, then they span them over every affine open `Z' ≤ Z`. -/
theorem span_restrict_eq_top_of_le (F : X.Modules) [F.IsQuasicoherent] {V Z Z' : X.Opens}
    (hZ : IsAffineOpen Z) (hZ' : IsAffineOpen Z') (hZV : Z ≤ V) (hZ'Z : Z' ≤ Z)
    (A : Set Γ(F, V))
    (h : Submodule.span Γ(X, Z) (F.presheaf.map (homOfLE hZV).op '' A) = ⊤) :
    Submodule.span Γ(X, Z') (F.presheaf.map (homOfLE (hZ'Z.trans hZV)).op '' A) = ⊤ := by
  have key := span_image_span F hZ'Z (F.presheaf.map (homOfLE hZV).op '' A)
  rw [h, image_res_res F hZV hZ'Z A] at key
  rw [← key]
  have hcoe : ((⊤ : Submodule Γ(X, Z) Γ(F, Z)) : Set Γ(F, Z)) = Set.univ := by
    ext x; simp
  rw [hcoe, Set.image_univ]
  exact span_range_restrict_eq_top F hZ hZ' hZ'Z

/-- Let `F` be quasi-coherent, `V` an affine open and `a` a function on `V` such that the sections
of `F` over the basic open of `a` are finite. Then finitely many sections over `V` span them. -/
private theorem exists_finite_span_basicOpen (F : X.Modules) [F.IsQuasicoherent] {V : X.Opens}
    (hV : IsAffineOpen V) (a : Γ(X, V))
    (hfin : Module.Finite Γ(X, X.basicOpen a) Γ(F, X.basicOpen a)) :
    ∃ B : Set Γ(F, V), B.Finite ∧ Submodule.span Γ(X, X.basicOpen a)
      (F.presheaf.map (homOfLE (X.basicOpen_le a)).op '' B) = ⊤ := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := Γ(X, X.basicOpen a))
    (M := Γ(F, X.basicOpen a))
  choose B hBfin hBspan using fun i : Fin n ↦
    exists_finite_subset_span F ⟨V, hV⟩ ⟨X.basicOpen a, hV.basicOpen a⟩ (g i)
  refine ⟨⋃ i, B i, Set.finite_iUnion hBfin, ?_⟩
  rw [eq_top_iff, ← hg, Submodule.span_le]
  rintro y ⟨i, rfl⟩
  exact Submodule.span_mono (Set.image_mono (Set.subset_iUnion B i)) (hBspan i (X.basicOpen_le a))

/-- Let `F` be quasi-coherent, and let `Z` and `V` be affine opens with `Z ≤ V`. If a set of
sections over `V` spans the sections over basic opens of `V` that cover `Z`, then it spans those
over `Z`. -/
private theorem span_restrict_eq_top_of_cover (F : X.Modules) [F.IsQuasicoherent] {V Z : X.Opens}
    (hV : IsAffineOpen V) (hZ : IsAffineOpen Z) (hZV : Z ≤ V) (A : Set Γ(F, V)) (s : Set Γ(X, V))
    (hs : ∀ x ∈ Z, ∃ a ∈ s, x ∈ X.basicOpen a)
    (hA : ∀ a ∈ s, Submodule.span Γ(X, X.basicOpen a)
      (F.presheaf.map (homOfLE (X.basicOpen_le a)).op '' A) = ⊤) :
    Submodule.span Γ(X, Z) (F.presheaf.map (homOfLE hZV).op '' A) = ⊤ := by
  have hr (a : Γ(X, V)) : X.basicOpen (X.presheaf.map (homOfLE hZV).op a) = Z ⊓ X.basicOpen a :=
    Scheme.basicOpen_res _ _ _
  have hspan : Ideal.span (X.presheaf.map (homOfLE hZV).op '' s) = ⊤ := by
    refine span_eq_top_of_forall_mem_basicOpen hZ _ fun x hx ↦ ?_
    obtain ⟨a, ha, hxa⟩ := hs x hx
    exact ⟨_, ⟨a, ha, rfl⟩, by rw [hr a]; exact ⟨hx, hxa⟩⟩
  refine eq_top_iff.2 fun t _ ↦ mem_span_restrict_of_forall_basicOpen F hZ hZV A t _ hspan ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [span_restrict_eq_top_of_le F (hV.basicOpen a) (hZ.basicOpen _) (X.basicOpen_le a)
    ((hr a).le.trans inf_le_right) A (hA a ha)]
  trivial

/-- Let `F` be quasi-coherent, `V` an affine open and `W ≤ V` a quasi-compact open such that the
sections of `F` over every affine open in `W` are a finite module. Then there are finitely many
sections of `F` over `V` whose restrictions span the sections over every affine open in `W`. -/
theorem exists_finite_spanning_subset (F : X.Modules) [F.IsQuasicoherent] {V W : X.Opens}
    (hV : IsAffineOpen V) (hWV : W ≤ V) (hW : IsCompact (W : Set X))
    (hfin : ∀ Z : X.Opens, IsAffineOpen Z → Z ≤ W → Module.Finite Γ(X, Z) Γ(F, Z)) :
    ∃ A : Set Γ(F, V), A.Finite ∧ ∀ (Z : X.Opens), IsAffineOpen Z → ∀ h : Z ≤ W,
      Submodule.span Γ(X, Z) (F.presheaf.map (homOfLE (h.trans hWV)).op '' A) = ⊤ := by
  obtain ⟨s, hs⟩ := hW.elim_finite_subcover
    (fun a : {a : Γ(X, V) // X.basicOpen a ≤ W} ↦ (X.basicOpen a.1 : Set X))
    (fun a ↦ (X.basicOpen a.1).isOpen) fun x hx ↦ by
      obtain ⟨a, ha, hxa⟩ := hV.exists_basicOpen_le (⟨x, hx⟩ : W) (hWV hx)
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩
  choose B hBfin hBspan using fun a : {a : Γ(X, V) // X.basicOpen a ≤ W} ↦
    exists_finite_span_basicOpen F hV a.1 (hfin _ (hV.basicOpen a.1) a.2)
  refine ⟨⋃ a ∈ s, B a, s.finite_toSet.biUnion fun a _ ↦ hBfin a, fun Z hZ hZW ↦
    span_restrict_eq_top_of_cover F hV hZ (hZW.trans hWV) _
      (Subtype.val '' (s : Set {a : Γ(X, V) // X.basicOpen a ≤ W})) ?_ ?_⟩
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs (hZW hx))
    exact ⟨a.1, ⟨a, ha, rfl⟩, hxa⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [eq_top_iff, ← hBspan a]
    exact Submodule.span_mono (Set.image_mono (Set.subset_biUnion_of_mem ha))

end DCAG.AlgebraicGeometry.AffineFiniteTypeSections
