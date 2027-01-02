/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ExcisionGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Functor
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Gluing objects along an excision square of triangulated categories

Let `a_U : C ⥤ C_U`, `a_V : C ⥤ C_V`, `b_U : C_U ⥤ C_P` and `b_V : C_V ⥤ C_P` be functors of
pretriangulated categories with right adjoints `R_U`, `R_V` and `S_V` of `a_U`, `a_V` and `b_V`. An
example are the restrictions of the derived categories of quasi-coherent modules for an elementary
distinguished square `(U ⊆ W, V ⟶ W)` of algebraic spaces with `P = U ×_W V`. Suppose:

* the counits of `a_U ⊣ R_U` and `b_V ⊣ S_V` are isomorphisms;
* `a_V(R_U(A)) ≅ S_V(b_U(A))` for all `A`;
* if `b_V(N) = 0`, then `a_U(R_V(N)) = 0` and the counit `a_V(R_V(N)) ⟶ N` is an isomorphism.

## Main results

* `CategoryTheory.Pretriangulated.exists_glue_of_excision`: objects `A` of `C_U` and `B` of `C_V`
  with `b_U(A) ≅ b_V(B)` are the images of one object of `C`.
* `CategoryTheory.Pretriangulated.isZero_of_orthogonal_glue`: a criterion for an object of `C` to be
  zero.
* `CategoryTheory.Pretriangulated.isIso_counit_of_isIso_unit`: for adjunctions `s ⊣ a ⊣ R` the
  counit of `a ⊣ R` is an isomorphism if the unit of `s ⊣ a` is.

## References

* [Stacks Project, Tag 08HB](https://stacks.math.columbia.edu/tag/08HB)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.Pretriangulated

variable {C CU CV CP : Type*} [Category* C] [Category* CU] [Category* CV] [Category* CP]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [Preadditive CU] [HasZeroObject CU] [HasShift CU ℤ] [∀ n : ℤ, (shiftFunctor CU n).Additive]
  [Pretriangulated CU]
  [Preadditive CV] [HasZeroObject CV] [HasShift CV ℤ] [∀ n : ℤ, (shiftFunctor CV n).Additive]
  [Pretriangulated CV]
  [Preadditive CP] [HasZeroObject CP] [HasShift CP ℤ] [∀ n : ℤ, (shiftFunctor CP n).Additive]
  [Pretriangulated CP]

/-- If the counit of `L ⊣ G` is an isomorphism, then so is the image under `L` of the unit. -/
private theorem isIso_map_unit_of_isIso_counit {C' D' : Type*} [Category* C'] [Category* D']
    {L : C' ⥤ D'} {G : D' ⥤ C'} (adj : L ⊣ G) [IsIso adj.counit] (X : C') :
    IsIso (L.map (adj.unit.app X)) :=
  isIso_of_comp_hom_eq_id (adj.counit.app (L.obj X)) (adj.left_triangle_components X)

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Pretriangulated CU] in
/-- If `L(K) = 0`, then every morphism from a shift of `K` to an object in the image of the right
adjoint of `L` is zero. -/
private theorem eq_zero_of_isZero_obj {L : C ⥤ CU} {G : CU ⥤ C} [L.CommShift ℤ]
    (adj : L ⊣ G) {K : C} (hK : IsZero (L.obj K)) {Y : CU} (n : ℤ)
    (z : K⟦n⟧ ⟶ G.obj Y) : z = 0 := by
  have := adj.isRightAdjoint
  obtain ⟨w, rfl⟩ := (adj.homEquiv _ _).surjective z
  have hKn : IsZero (L.obj (K⟦n⟧)) :=
    ((shiftFunctor CU n).map_isZero hK).of_iso ((L.commShiftIso n).app K)
  rw [hKn.eq_of_src w 0, Adjunction.homEquiv_unit]
  simp

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive CV] [HasZeroObject CV]
  [∀ n : ℤ, (shiftFunctor CV n).Additive] [Pretriangulated CV] in
/-- Let `L ⊣ G` be an adjunction that commutes with the shift. The adjoint `X ⟶ G(Y⟦1⟧) ≅ G(Y)⟦1⟧`
of a morphism `L(X) ⟶ Y⟦1⟧` gives back this morphism by the counit at `Y`. -/
private theorem map_homEquiv_comp_commShiftIso_comp_counit {L : C ⥤ CV} {G : CV ⥤ C}
    [L.CommShift ℤ] [G.CommShift ℤ] (adj : L ⊣ G) [adj.CommShift ℤ] {X : C} {Y : CV}
    (φ : L.obj X ⟶ Y⟦(1 : ℤ)⟧) :
    L.map (adj.homEquiv _ _ φ ≫ (G.commShiftIso (1 : ℤ)).hom.app Y) ≫
      (L.commShiftIso (1 : ℤ)).hom.app (G.obj Y) ≫ (adj.counit.app Y)⟦(1 : ℤ)⟧' = φ := by
  have key := adj.commShiftIso_hom_app_counit_app_shift (A := ℤ) 1 Y
  rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at key
  rw [Functor.map_comp, Category.assoc, key]
  exact (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

/-- In the situation of the module docstring, objects `A` of `C_U` and `B` of `C_V` with
`b_U(A) ≅ b_V(B)` are the images of one object of `C`. -/
theorem exists_glue_of_excision {aU : C ⥤ CU} {aV : C ⥤ CV} {bU : CU ⥤ CP} {bV : CV ⥤ CP}
    [aU.CommShift ℤ] [aU.IsTriangulated] [aV.CommShift ℤ] [aV.IsTriangulated]
    [bV.CommShift ℤ] [bV.IsTriangulated]
    {RU : CU ⥤ C} {RV : CV ⥤ C} {SV : CP ⥤ CV}
    (adjU : aU ⊣ RU) (adjV : aV ⊣ RV) (adjι : bV ⊣ SV)
    [IsIso adjU.counit] [IsIso adjι.counit]
    (β : ∀ A : CU, aV.obj (RU.obj A) ≅ SV.obj (bU.obj A))
    (hUV : ∀ N : CV, IsZero (bV.obj N) → IsZero (aU.obj (RV.obj N)))
    (hexc : ∀ N : CV, IsZero (bV.obj N) → IsIso (adjV.counit.app N))
    (A : CU) (B : CV) (c : bU.obj A ≅ bV.obj B) :
    ∃ E : C, Nonempty (aU.obj E ≅ A) ∧ Nonempty (aV.obj E ≅ B) := by
  let := adjV.rightAdjointCommShift ℤ
  have := adjV.commShift_of_leftAdjoint ℤ
  obtain ⟨Z, g₀, h₀, hT₀⟩ := distinguished_cocone_triangle (adjι.unit.app B)
  let TB := (Triangle.mk (adjι.unit.app B) g₀ h₀).invRotate
  have hTB : TB ∈ distTriang CV := inv_rot_of_distTriang _ hT₀
  have hBT : IsZero (bV.obj TB.obj₁) := Triangle.isZero₁_of_isIso₂ _
    (bV.map_distinguished _ hTB) (isIso_map_unit_of_isIso_counit adjι B)
  let e₃ : aV.obj (RU.obj A) ≅ SV.obj (bV.obj B) := β A ≪≫ SV.mapIso c
  obtain ⟨E, f, g, hE⟩ := distinguished_cocone_triangle₂
    (adjV.homEquiv _ _ (e₃.hom ≫ TB.mor₃) ≫ (RV.commShiftIso (1 : ℤ)).hom.app TB.obj₁)
  refine ⟨E, ⟨?_⟩, ⟨?_⟩⟩
  · have : IsIso (aU.map g) :=
      (Triangle.isZero₁_iff_isIso₂ _ (aU.map_distinguished _ hE)).1 (hUV _ hBT)
    have : IsIso (adjU.counit.app A) := NatIso.isIso_app_of_isIso adjU.counit _
    exact asIso (aU.map g) ≪≫ asIso (adjU.counit.app A)
  · have := hexc _ hBT
    exact (shiftFunctor CV (1 : ℤ)).preimageIso (Triangle.π₃.mapIso
      (exists_iso_of_arrow_iso _ _ (rot_of_distTriang _
        (rot_of_distTriang _ (aV.map_distinguished _ hE)))
      (rot_of_distTriang _ (rot_of_distTriang _ hTB)) (Arrow.isoMk e₃
        ((shiftFunctor CV (1 : ℤ)).mapIso (asIso (adjV.counit.app TB.obj₁)))
        ((Category.assoc _ _ _).trans
          (map_homEquiv_comp_commShiftIso_comp_counit adjV _)).symm)).choose)

omit [HasZeroObject C] [Pretriangulated C] in
/-- If all morphisms from the shifts of `K` to `X` are zero, then so are those to `X⟦1⟧`. -/
theorem hom_shift_one_eq_zero {K X : C} (h : ∀ (n : ℤ) (y : K⟦n⟧ ⟶ X), y = 0) (n : ℤ)
    (z : K⟦n⟧ ⟶ X⟦(1 : ℤ)⟧) : z = 0 := by
  let e1 : K⟦n⟧⟦(-1 : ℤ)⟧ ≅ K⟦n + -1⟧ := ((shiftFunctorAdd' C n (-1) (n + -1) rfl).app K).symm
  let e2 : X⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧ ≅ X :=
    (shiftFunctorCompIsoId C (1 : ℤ) (-1) (add_neg_cancel 1)).app X
  have h0 : e1.inv ≫ z⟦(-1 : ℤ)⟧' ≫ e2.hom = 0 := h _ _
  have h1 : z⟦(-1 : ℤ)⟧' = 0 := by simpa using congrArg (fun t ↦ e1.hom ≫ t ≫ e2.inv) h0
  exact (shiftFunctor C (-1)).map_injective (by rw [h1, Functor.map_zero])

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject CU] [∀ n : ℤ, (shiftFunctor CU n).Additive] [Pretriangulated CU] in
/-- Let `L ⊣ G` be an adjunction with `L(E) ≅ A ⊞ B`, such that the unit is an isomorphism at `M`.
If all morphisms from the shifts of `E` to `M` are zero, then so are those from the shifts of `A`
to `L(M)`. -/
private theorem eq_zero_of_iso_biprod {L : C ⥤ CU} {G : CU ⥤ C} [L.CommShift ℤ]
    [G.PreservesZeroMorphisms] (adj : L ⊣ G) {E M : C} {A B : CU} [HasBinaryBiproduct A B]
    (e : L.obj E ≅ A ⊞ B) [IsIso (adj.unit.app M)] (hE : ∀ (n : ℤ) (x : E⟦n⟧ ⟶ M), x = 0) (n : ℤ)
    (x : A⟦n⟧ ⟶ L.obj M) : x = 0 := by
  refine (cancel_epi ((L.commShiftIso n).hom.app E ≫ (e.hom ≫ biprod.fst)⟦n⟧')).1 ?_
  rw [comp_zero]
  refine (adj.homEquiv _ _).injective ?_
  rw [← cancel_mono (inv (adj.unit.app M)), hE n (_ ≫ inv (adj.unit.app M)), adj.homEquiv_unit,
    Functor.map_zero, comp_zero, zero_comp]

omit [Pretriangulated CP] in
/-- In the situation of the module docstring, let an object of `C` with zero images in `C_U` and
`C_V` be zero. Let `G` be a weak generator of `C_U` and `E` an object of `C` with
`a_U(E) ≅ G ⊞ G⟦1⟧`. Let `K` be an object of `C_V` with `b_V(K) = 0`, such that an object `N` with
`b_V(N) = 0` is zero if all morphisms from the shifts of `K` to `N` are zero. If all morphisms from
the shifts of `E` to `M` and from the shifts of `K` to `a_V(M)` are zero, then `M = 0`. -/
theorem isZero_of_orthogonal_glue {aU : C ⥤ CU} {aV : C ⥤ CV} {bU : CU ⥤ CP} {bV : CV ⥤ CP}
    [aU.CommShift ℤ] [aU.IsTriangulated] [aV.CommShift ℤ] [aV.IsTriangulated]
    [bV.CommShift ℤ] [bU.PreservesZeroMorphisms]
    {RU : CU ⥤ C} {SV : CP ⥤ CV} (adjU : aU ⊣ RU) (adjι : bV ⊣ SV) [IsIso adjU.counit]
    (γ : aU ⋙ bU ≅ aV ⋙ bV) (β : ∀ A : CU, aV.obj (RU.obj A) ≅ SV.obj (bU.obj A))
    (hloc : ∀ N : C, IsZero (aU.obj N) → IsZero (aV.obj N) → IsZero N)
    (K : CV) (hK0 : IsZero (bV.obj K))
    (hdet : ∀ N : CV, IsZero (bV.obj N) → (∀ (n : ℤ) (x : K⟦n⟧ ⟶ N), x = 0) → IsZero N)
    (G : CU) (hG : ∀ A : CU, (∀ (n : ℤ) (x : G⟦n⟧ ⟶ A), x = 0) → IsZero A)
    (E : C) (eE : aU.obj E ≅ G ⊞ G⟦(1 : ℤ)⟧) (M : C)
    (hE : ∀ (n : ℤ) (x : E⟦n⟧ ⟶ M), x = 0) (hK : ∀ (n : ℤ) (y : K⟦n⟧ ⟶ aV.obj M), y = 0) :
    IsZero M := by
  let := adjU.rightAdjointCommShift ℤ
  have := adjU.commShift_of_leftAdjoint ℤ
  have := adjU.isRightAdjoint
  have := adjι.isRightAdjoint
  have hη := isIso_map_unit_of_isIso_counit adjU M
  obtain ⟨N, g, h, hT⟩ := distinguished_cocone_triangle (adjU.unit.app M)
  have hNU : IsZero (aU.obj N) :=
    Triangle.isZero₃_of_isIso₁ _ (aU.map_distinguished _ hT) hη
  have hNV : IsZero (aV.obj N) := by
    refine hdet _ ((Functor.map_isZero bU hNU).of_iso (γ.symm.app N)) fun n y ↦ ?_
    have h₃ : y ≫ (aV.mapTriangle.obj (Triangle.mk (adjU.unit.app M) g h)).mor₃ = 0 :=
      hom_shift_one_eq_zero hK n _
    obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₃ _ (aV.map_distinguished _ hT) y h₃
    have hz0 : z = 0 := by
      refine (cancel_mono (β (aU.obj M)).hom).1 ?_
      exact (eq_zero_of_isZero_obj adjι hK0 n _).trans zero_comp.symm
    rw [hz, hz0]
    exact zero_comp
  have : IsIso (adjU.unit.app M) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hloc N hNU hNV)
  have hMU : IsZero (aU.obj M) := hG _ (eq_zero_of_iso_biprod adjU eE hE)
  exact (Functor.map_isZero RU hMU).of_iso (asIso (adjU.unit.app M))

/-- Let `L ⊣ G` be an adjunction such that `L` is exact and the counit is an isomorphism. Let `K` be
an object with `L(K) = 0`, such that an object `N` with `L(N) = 0` is zero if all morphisms from the
shifts of `K` to `N` are zero. If all morphisms from the shifts of `K` to `E` are zero, then the
unit `E ⟶ G(L(E))` is an isomorphism. -/
theorem isIso_unit_of_rightOrthogonal {L : C ⥤ CU} {G : CU ⥤ C} [L.CommShift ℤ]
    [L.IsTriangulated] (adj : L ⊣ G) [IsIso adj.counit] (K : C) (hLK : IsZero (L.obj K))
    (hdet : ∀ N : C, IsZero (L.obj N) → (∀ (n : ℤ) (x : K⟦n⟧ ⟶ N), x = 0) → IsZero N)
    (E : C) (hE : ∀ (n : ℤ) (x : K⟦n⟧ ⟶ E), x = 0) : IsIso (adj.unit.app E) := by
  have := adj.isRightAdjoint
  have hη := isIso_map_unit_of_isIso_counit adj E
  obtain ⟨N, g, h, hT⟩ := distinguished_cocone_triangle (adj.unit.app E)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hdet N ?_ fun n y ↦ ?_)
  · exact Triangle.isZero₃_of_isIso₁ _ (L.map_distinguished _ hT) hη
  · obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₃ _ hT y (hom_shift_one_eq_zero hE n _)
    rw [hz, eq_zero_of_isZero_obj adj hLK n z]
    exact zero_comp

/-- The counit of `L ⊣ R` is an isomorphism at `N` if and only if `Hom(N, M) ⟶ Hom(R(N), R(M))` is
bijective for all `M`. -/
@[sga "4 IV 9.1.1" "more general"]
theorem _root_.CategoryTheory.Adjunction.isIso_counit_app_iff_bijective_map {C D : Type*}
    [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (N : D) :
    IsIso (adj.counit.app N) ↔ ∀ M : D, Function.Bijective (fun g : N ⟶ M ↦ R.map g) := by
  have key : ∀ (M : D) (g : N ⟶ M), R.map g = adj.homEquiv _ _ (adj.counit.app N ≫ g) := by
    intro M g
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      adj.right_triangle_components, Category.id_comp]
  constructor
  · intro h M
    have hpre : Function.Bijective (fun g : N ⟶ M ↦ adj.counit.app N ≫ g) :=
      ⟨fun g₁ g₂ hg ↦ (cancel_epi _).1 hg, fun f ↦ ⟨inv (adj.counit.app N) ≫ f, by simp⟩⟩
    have : (fun g : N ⟶ M ↦ R.map g) =
        (adj.homEquiv _ _) ∘ (fun g : N ⟶ M ↦ adj.counit.app N ≫ g) := funext (key M)
    rw [this]
    exact (adj.homEquiv _ _).bijective.comp hpre
  · intro h
    obtain ⟨g, hg⟩ := (h (L.obj (R.obj N))).2 (adj.unit.app (R.obj N))
    have hg' : R.map g = adj.unit.app (R.obj N) := hg
    refine ⟨g, ?_, ?_⟩
    · apply (adj.homEquiv _ _).injective
      rw [← key, hg', Adjunction.homEquiv_unit]
      simp
    · apply (h N).1
      simp [hg']

/-- Let `s ⊣ a ⊣ R` be adjunctions, and let `P` be a property such that `a(R(N))` has it if `N` has
it. If the unit `M ⟶ a(s(M))` is an isomorphism for all `M` with the property, then so is the counit
`a(R(N)) ⟶ N` for all `N` with the property. -/
theorem isIso_counit_of_isIso_unit {C D : Type*} [Category* C] [Category* D] {s : D ⥤ C}
    {a : C ⥤ D} {R : D ⥤ C} (adjS : s ⊣ a) (adjR : a ⊣ R) (P : ObjectProperty D)
    (hunit : ∀ M, P M → IsIso (adjS.unit.app M)) (hP : ∀ N, P N → P (a.obj (R.obj N)))
    (N : D) (hN : P N) : IsIso (adjR.counit.app N) := by
  have key : ∀ M, P M →
      Function.Bijective (fun f : M ⟶ a.obj (R.obj N) ↦ f ≫ adjR.counit.app N) := by
    intro M hM
    have := hunit M hM
    have heq : (fun f : M ⟶ a.obj (R.obj N) ↦ f ≫ adjR.counit.app N) =
        (fun h ↦ adjS.unit.app M ≫ h) ∘ (adjR.homEquiv _ _).symm ∘ (adjS.homEquiv _ _).symm := by
      funext f
      simp only [Function.comp_apply, Adjunction.homEquiv_counit, Functor.map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (adjS.unit.app M), adjS.unit_naturality f, Category.assoc,
        ← Category.assoc (adjS.unit.app (a.obj (R.obj N))),
        adjS.right_triangle_components (R.obj N)]
      exact congrArg (f ≫ ·) (Category.id_comp _).symm
    rw [heq]
    refine Function.Bijective.comp ?_ (((adjR.homEquiv _ _).symm.bijective).comp
      (adjS.homEquiv _ _).symm.bijective)
    exact ⟨fun h₁ h₂ h ↦ (cancel_epi (adjS.unit.app M)).1 h,
      fun y ↦ ⟨inv (adjS.unit.app M) ≫ y, by simp⟩⟩
  obtain ⟨σ, hσ⟩ := (key N hN).2 (𝟙 N)
  have hσ' : σ ≫ adjR.counit.app N = 𝟙 N := hσ
  have h : (adjR.counit.app N ≫ σ) ≫ adjR.counit.app N = 𝟙 _ ≫ adjR.counit.app N := by
    rw [assoc, hσ']
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact ⟨σ, (key _ (hP N hN)).1 h, hσ⟩

end CategoryTheory.Pretriangulated
