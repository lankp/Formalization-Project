/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Localization/IndexCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Preliminaries.DerivedCategories.Localization.Pretriangulated

/-!
# The filtered index category of a distinguished triangle

Let `W` be a saturated multiplicative system compatible with the triangulation of a pretriangulated
category. The morphisms from a distinguished triangle `T` to distinguished triangles all of whose
components are in `W` form a filtered category, and its three component functors are cofinal.

## Main results

* `CategoryTheory.MorphismProperty.IsSaturated.isFiltered_and_final_component`: the index category
  is filtered, and its component functors are cofinal.

## References

* [Stacks Project, Tag 05R9](https://stacks.math.columbia.edu/tag/05R9)
-/

@[expose] public section

universe v u

/-! ### The filtered index category of a distinguished triangle -/

section Index

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.MorphismProperty

section General

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

/-- A morphism `f : X ⟶ Y` and a morphism `s : X ⟶ X'` of `W` complete to a commutative square with
the side opposite to `s` in `W`. -/
lemma exists_leftSquare [W.HasLeftCalculusOfFractions] {X Y X' : C} (f : X ⟶ Y)
    (s : X ⟶ X') (hs : W s) :
    ∃ (Y' : C) (t : Y ⟶ Y') (_ : W t) (f' : X' ⟶ Y'), f ≫ t = s ≫ f' := by
  obtain ⟨ψ, hψ⟩ := (MorphismProperty.RightFraction.mk s hs f).exists_leftFraction
  exact ⟨ψ.Y', ψ.s, ψ.hs, ψ.f, hψ⟩

end General

/-- For an equivalence `e`, every morphism out of `e.functor.obj X` is, up to an isomorphism of its
target, the image of a morphism out of `X`. -/
private lemma exists_desc {C D : Type*} [Category C] [Category D] (e : C ≌ D) {X : C} {V : D}
    (w : e.functor.obj X ⟶ V) :
    ∃ (V' : C) (v : X ⟶ V') (k : V ≅ e.functor.obj V'), w ≫ k.hom = e.functor.map v := by
  refine ⟨e.inverse.obj V, e.unitIso.hom.app X ≫ e.inverse.map w,
    (e.counitIso.app V).symm, ?_⟩
  rw [Iso.symm_hom, Iso.comp_inv_eq, Functor.map_comp, Category.assoc]
  simp

section Completion

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {W : MorphismProperty C}

/-- `Completes W π`: for every distinguished triangle `S`, every morphism of `W` out of `π.obj S`
factors the image under `π` of a morphism of distinguished triangles out of `S` with components in
`W`. -/
private def Completes (W : MorphismProperty C) (π : Triangle C ⥤ C) : Prop :=
  ∀ (S : Triangle C), S ∈ distTriang C → ∀ (V : C) (v : π.obj S ⟶ V), W v →
    ∃ (S' : Triangle C) (_ : S' ∈ distTriang C) (φ : S ⟶ S') (u : V ⟶ π.obj S'),
      v ≫ u = π.map φ ∧ W φ.hom₁ ∧ W φ.hom₂ ∧ W φ.hom₃

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A morphism of `W` out of `X⟦n⟧` is, up to an isomorphism of its target, the shift of a morphism
of `W` out of `X`. -/
private lemma exists_shift_desc (hW : W.IsSaturated) [W.IsCompatibleWithShift ℤ] {X V : C}
    (n : ℤ) (w : X⟦n⟧ ⟶ V) (hw : W w) :
    ∃ (V' : C) (v : X ⟶ V') (_ : W v) (k : V ≅ V'⟦n⟧), w ≫ k.hom = v⟦n⟧' := by
  obtain ⟨V', v, k, hk⟩ := exists_desc (shiftEquiv C n) w
  have := hW.isMultiplicative
  refine ⟨V', v, (MorphismProperty.IsCompatibleWithShift.iff W v n).1 ?_, k, hk⟩
  rw [show v⟦n⟧' = w ≫ k.hom from hk.symm]
  exact W.comp_mem _ _ hw (hW.isomorphisms_le k.hom inferInstance)

/-- `Completes` passes from a vertex to its shifts. -/
private lemma completes_shift (hW : W.IsSaturated) [W.IsCompatibleWithShift ℤ]
    {π : Triangle C ⥤ C} (hπ : Completes W π) (n : ℤ) :
    Completes W (π ⋙ shiftFunctor C n) := by
  intro S hS V w hw
  obtain ⟨V', v, hv, k, hk⟩ := exists_shift_desc hW n w hw
  obtain ⟨S', hS', φ, u, hu, h₁, h₂, h₃⟩ := hπ S hS V' v hv
  refine ⟨S', hS', φ, k.hom ≫ u⟦n⟧', ?_, h₁, h₂, h₃⟩
  rw [← Category.assoc, hk]
  exact ((shiftFunctor C n).map_comp _ _).symm.trans congr((shiftFunctor C n).map $hu)

variable [W.IsCompatibleWithTriangulation] [W.HasLeftCalculusOfFractions]

/-- `Completes` holds at the first vertex. -/
private lemma completes_π₁ : Completes W Triangle.π₁ := by
  intro S hS V v hv
  obtain ⟨Y', t, ht, f', hf'⟩ := exists_leftSquare S.mor₁ v hv
  obtain ⟨Z', g', h', hS'⟩ := distinguished_cocone_triangle f'
  obtain ⟨c, hc, hc₂, hc₃⟩ :=
    MorphismProperty.compatible_with_triangulation (W := W) S (Triangle.mk f' g' h') hS hS'
      v t hv ht hf'
  exact ⟨Triangle.mk f' g' h', hS', Triangle.homMk _ _ v t c hf' hc₂ hc₃, 𝟙 _,
    Category.comp_id v, hv, ht, hc⟩

omit [W.HasLeftCalculusOfFractions] in
/-- A morphism with components in `W` out of the rotation of `T` gives one out of `T` into the
inverse rotation of its target. -/
private lemma exists_invRotate_hom (hW : W.IsSaturated) {T S : Triangle C} (φ : T.rotate ⟶ S)
    (h₁ : W φ.hom₁) (h₂ : W φ.hom₂) (h₃ : W φ.hom₃) :
    ∃ ψ : T ⟶ S.invRotate, W ψ.hom₁ ∧ W ψ.hom₂ ∧ W ψ.hom₃ ∧
      ψ.hom₂ = φ.hom₁ ∧ ψ.hom₃ = φ.hom₂ := by
  have := hW.isMultiplicative
  refine ⟨rotCompInvRot.hom.app T ≫ (invRotate C).map φ, ?_, ?_, ?_,
    Category.id_comp _, Category.id_comp _⟩
  · exact W.comp_mem _ _
      (hW.isomorphisms_le
        ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by lia)).inv.app T.obj₁) inferInstance)
      ((MorphismProperty.IsCompatibleWithShift.iff W φ.hom₃ (-1 : ℤ)).2 h₃)
  · exact W.comp_mem _ _ (W.id_mem T.obj₂) h₁
  · exact W.comp_mem _ _ (W.id_mem T.obj₃) h₂

/-- `Completes` holds at the second vertex. -/
private lemma completes_π₂ (hW : W.IsSaturated) : Completes W Triangle.π₂ := by
  intro T hT V v hv
  obtain ⟨S, hS, φ, u, hu, h₁, h₂, h₃⟩ := completes_π₁ T.rotate (rot_of_distTriang T hT) V v hv
  obtain ⟨ψ, k₁, k₂, k₃, e₂, _⟩ := exists_invRotate_hom hW φ h₁ h₂ h₃
  exact ⟨S.invRotate, inv_rot_of_distTriang S hS, ψ, u, hu.trans e₂.symm, k₁, k₂, k₃⟩

/-- `Completes` holds at the third vertex. -/
private lemma completes_π₃ (hW : W.IsSaturated) : Completes W Triangle.π₃ := by
  intro T hT V v hv
  obtain ⟨S, hS, φ, u, hu, h₁, h₂, h₃⟩ :=
    completes_π₂ hW T.rotate (rot_of_distTriang T hT) V v hv
  obtain ⟨ψ, k₁, k₂, k₃, _, e₃⟩ := exists_invRotate_hom hW φ h₁ h₂ h₃
  exact ⟨S.invRotate, inv_rot_of_distTriang S hS, ψ, u, hu.trans e₃.symm, k₁, k₂, k₃⟩

end Completion

section Objects

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects of the index category of `T`: morphisms with components in `W` from `T` to a
distinguished triangle. -/
private def objProp (W : MorphismProperty C) (T : Triangle C) : ObjectProperty (Under T) :=
  fun A ↦ A.right ∈ distTriang C ∧ W A.hom.hom₁ ∧ W A.hom.hom₂ ∧ W A.hom.hom₃

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The image under a functor `π` of the triangle that a morphism of `Under T` makes commute. -/
private lemma map_under_w {T : Triangle C} (π : Triangle C ⥤ C) {A B : Under T} (β : A ⟶ B) :
    π.map A.hom ≫ π.map β.right = π.map B.hom := by
  rw [← π.map_comp, CategoryTheory.Under.w]

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Morphisms of `Under T` that agree at a vertex agree there after composition with a morphism. -/
private lemma map_right_congr {T : Triangle C} {π : Triangle C ⥤ C} {A B Z : Under T}
    {f g : A ⟶ B} (β : B ⟶ Z) (h : π.map f.right = π.map g.right) :
    π.map (f ≫ β).right = π.map (g ≫ β).right := by
  simp only [CategoryTheory.Under.comp_right, π.map_comp, h]

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A square between two vertices stays commutative when its target is replaced along a morphism of
triangles. -/
private lemma comp_sq {π ρ : Triangle C ⥤ C} (μ : π ⟶ ρ) {A B B' : Triangle C}
    (p : π.obj A ⟶ π.obj B) (r : ρ.obj A ⟶ ρ.obj B) (β : B ⟶ B')
    (h : μ.app A ≫ r = p ≫ μ.app B) :
    μ.app A ≫ r ≫ ρ.map β = (p ≫ π.map β) ≫ μ.app B' := by
  rw [← Category.assoc, h, Category.assoc, ← μ.naturality, ← Category.assoc]

/-- Three morphisms between the vertices of `A` and `B`, compatible with the morphisms from `T` but
not required to form a morphism of triangles. -/
private structure Cand {T : Triangle C} (A B : Under T) where
  /-- The component at the first vertex. -/
  app₁ : A.right.obj₁ ⟶ B.right.obj₁
  /-- The component at the second vertex. -/
  app₂ : A.right.obj₂ ⟶ B.right.obj₂
  /-- The component at the third vertex. -/
  app₃ : A.right.obj₃ ⟶ B.right.obj₃
  /-- Compatibility with the structural morphisms at the first vertex. -/
  w₁ : A.hom.hom₁ ≫ app₁ = B.hom.hom₁
  /-- Compatibility with the structural morphisms at the second vertex. -/
  w₂ : A.hom.hom₂ ≫ app₂ = B.hom.hom₂
  /-- Compatibility with the structural morphisms at the third vertex. -/
  w₃ : A.hom.hom₃ ≫ app₃ = B.hom.hom₃

/-- The composition of a candidate with a morphism of `Under T`. -/
private def Cand.comp {T : Triangle C} {A B B' : Under T} (c : Cand A B) (β : B ⟶ B') :
    Cand A B' where
  app₁ := c.app₁ ≫ β.right.hom₁
  app₂ := c.app₂ ≫ β.right.hom₂
  app₃ := c.app₃ ≫ β.right.hom₃
  w₁ := by rw [← Category.assoc, c.w₁]; exact map_under_w Triangle.π₁ β
  w₂ := by rw [← Category.assoc, c.w₂]; exact map_under_w Triangle.π₂ β
  w₃ := by rw [← Category.assoc, c.w₃]; exact map_under_w Triangle.π₃ β

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The shift of the first component of `Cand.comp`. -/
private lemma Cand.comp_app₁_shift {T : Triangle C} {A B B' : Under T} (c : Cand A B)
    (β : B ⟶ B') : (c.comp β).app₁⟦(1 : ℤ)⟧' =
      c.app₁⟦(1 : ℤ)⟧' ≫ (Triangle.π₁ ⋙ shiftFunctor C (1 : ℤ)).map β.right :=
  Functor.map_comp _ _ _

/-- A candidate whose three squares commute, as a morphism of `Under T`. -/
private def Cand.toHom {T : Triangle C} {A B : Under T} (c : Cand A B)
    (h₁ : A.right.mor₁ ≫ c.app₂ = c.app₁ ≫ B.right.mor₁)
    (h₂ : A.right.mor₂ ≫ c.app₃ = c.app₂ ≫ B.right.mor₂)
    (h₃ : A.right.mor₃ ≫ c.app₁⟦(1 : ℤ)⟧' = c.app₃ ≫ B.right.mor₃) : A ⟶ B :=
  CategoryTheory.Under.homMk (Triangle.homMk _ _ c.app₁ c.app₂ c.app₃ h₁ h₂ h₃)
    (Triangle.hom_ext _ _ c.w₁ c.w₂ c.w₃)

variable {W : MorphismProperty C} [W.IsCompatibleWithTriangulation]
  [W.HasLeftCalculusOfFractions]

omit [W.IsCompatibleWithTriangulation] in
/-- A morphism of `W` out of a vertex of an object `A` of the index category factors the image of a
morphism from `A` to another object. -/
private lemma exists_extension {T : Triangle C} {π : Triangle C ⥤ C} (hπ : Completes W π)
    {A : Under T} (hA : objProp W T A) {V : C} (v : π.obj A.right ⟶ V) (hv : W v) :
    ∃ (B : Under T) (_ : objProp W T B) (β : A ⟶ B) (u : V ⟶ π.obj B.right),
      v ≫ u = π.map β.right := by
  obtain ⟨S, hS, φ, u, hu, h₁, h₂, h₃⟩ := hπ A.right hA.1 V v hv
  exact ⟨CategoryTheory.Under.mk (A.hom ≫ φ),
    ⟨hS, W.comp_mem _ _ hA.2.1 h₁, W.comp_mem _ _ hA.2.2.1 h₂, W.comp_mem _ _ hA.2.2.2 h₃⟩,
    CategoryTheory.Under.homMk φ rfl, u, hu⟩

omit [W.IsCompatibleWithTriangulation] in
/-- Two morphisms into a vertex of an object `B` that agree after composition with a morphism of `W`
agree after a morphism from `B` to another object. -/
private lemma exists_extension_comp_eq {T : Triangle C} {π : Triangle C ⥤ C}
    (hπ : Completes W π) {B : Under T} (hB : objProp W T B) {U U' : C}
    (f g : U ⟶ π.obj B.right) (w : U' ⟶ U) (hw : W w) (h : w ≫ f = w ≫ g) :
    ∃ (B' : Under T) (_ : objProp W T B') (β : B ⟶ B'),
      f ≫ π.map β.right = g ≫ π.map β.right := by
  obtain ⟨V, s, hs, hsq⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext f g w hw h
  obtain ⟨B', hB', β, u, hu⟩ := exists_extension hπ hB s hs
  refine ⟨B', hB', β, ?_⟩
  rw [← hu]
  simp only [← Category.assoc]
  rw [hsq]

omit [W.IsCompatibleWithTriangulation] in
/-- For objects `A` and `B` of the index category there is a morphism `B ⟶ B'` such that the vertex
of `A` maps to that of `B'`, compatibly with the morphisms from `T`. -/
private lemma exists_component {T : Triangle C} {π : Triangle C ⥤ C} (hπ : Completes W π)
    {A B : Under T} (hA : W (π.map A.hom)) (hB : objProp W T B) :
    ∃ (B' : Under T) (_ : objProp W T B') (_ : B ⟶ B') (a : π.obj A.right ⟶ π.obj B'.right),
      π.map A.hom ≫ a = π.map B'.hom := by
  obtain ⟨V, t, ht, a, ha⟩ := exists_leftSquare (π.map B.hom) (π.map A.hom) hA
  obtain ⟨B', hB', β, u, hu⟩ := exists_extension hπ hB t ht
  exact ⟨B', hB', β, a ≫ u, by rw [← Category.assoc, ← ha, Category.assoc, hu, map_under_w]⟩

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [W.IsCompatibleWithTriangulation] in
/-- A component compatible with the morphisms from `T` stays so after a morphism of `Under T`. -/
private lemma comp_component {T : Triangle C} {π : Triangle C ⥤ C} {A B B' : Under T}
    (a : π.obj A.right ⟶ π.obj B.right) (β : B ⟶ B')
    (h : π.map A.hom ≫ a = π.map B.hom) :
    π.map A.hom ≫ a ≫ π.map β.right = π.map B'.hom := by
  rw [← Category.assoc, h, map_under_w]

omit [W.IsCompatibleWithTriangulation] in
/-- Two parallel morphisms of the index category agree at a given vertex after a further
morphism. -/
private lemma exists_equalize {T : Triangle C} {π : Triangle C ⥤ C} (hπ : Completes W π)
    {A B : Under T} (hA : W (π.map A.hom)) (hB : objProp W T B) (f g : A ⟶ B) :
    ∃ (Z : Under T) (_ : objProp W T Z) (β : B ⟶ Z),
      π.map (f ≫ β).right = π.map (g ≫ β).right := by
  obtain ⟨Z, hZ, β, hβ⟩ := exists_extension_comp_eq hπ hB (π.map f.right) (π.map g.right)
    (π.map A.hom) hA (by rw [map_under_w, map_under_w])
  exact ⟨Z, hZ, β, by simpa only [CategoryTheory.Under.comp_right, π.map_comp] using hβ⟩

omit [W.IsCompatibleWithTriangulation] in
/-- Components at two vertices, each compatible with the morphisms from `T`, form a commutative
square after a morphism from `B` to another object. -/
private lemma exists_sq {T : Triangle C} {π ρ : Triangle C ⥤ C} (μ : π ⟶ ρ)
    (hρ : Completes W ρ) {A B : Under T} (hA : W (π.map A.hom)) (hB : objProp W T B)
    (p : π.obj A.right ⟶ π.obj B.right) (r : ρ.obj A.right ⟶ ρ.obj B.right)
    (hp : π.map A.hom ≫ p = π.map B.hom) (hr : ρ.map A.hom ≫ r = ρ.map B.hom) :
    ∃ (B' : Under T) (_ : objProp W T B') (β : B ⟶ B'),
      μ.app A.right ≫ r ≫ ρ.map β.right = (p ≫ π.map β.right) ≫ μ.app B'.right := by
  obtain ⟨B', hB', β, hβ⟩ := exists_extension_comp_eq hρ hB (μ.app A.right ≫ r)
    (p ≫ μ.app B.right) (π.map A.hom) hA (by
      rw [← Category.assoc, μ.naturality, Category.assoc, hr, ← Category.assoc, hp,
        μ.naturality])
  refine ⟨B', hB', β, ?_⟩
  rw [Category.assoc, μ.naturality]
  simp only [← Category.assoc]
  exact hβ

/-- For objects `A` and `B` of the index category there are a morphism `B ⟶ B'` and a candidate from
`A` to `B'`. -/
private lemma exists_cand (hW : W.IsSaturated) {T : Triangle C} {A B : Under T}
    (hA : objProp W T A) (hB : objProp W T B) :
    ∃ (B' : Under T) (_ : objProp W T B') (_ : B ⟶ B'), Nonempty (Cand A B') := by
  obtain ⟨B₁, hB₁, β₁, a₁, e₁⟩ := exists_component completes_π₁ (A := A) hA.2.1 hB
  obtain ⟨B₂, hB₂, β₂, a₂, e₂⟩ := exists_component (completes_π₂ hW) (A := A) hA.2.2.1 hB₁
  obtain ⟨B₃, hB₃, β₃, a₃, e₃⟩ := exists_component (completes_π₃ hW) (A := A) hA.2.2.2 hB₂
  exact ⟨B₃, hB₃, β₁ ≫ β₂ ≫ β₃,
    ⟨⟨_, _, a₃, comp_component a₁ (β₂ ≫ β₃) e₁, comp_component a₂ β₃ e₂, e₃⟩⟩⟩

/-- Two objects of the index category map to a common one. -/
private lemma exists_cocone (hW : W.IsSaturated) {T : Triangle C} {A B : Under T}
    (hA : objProp W T A) (hB : objProp W T B) :
    ∃ (Z : Under T) (_ : objProp W T Z), Nonempty (A ⟶ Z) ∧ Nonempty (B ⟶ Z) := by
  obtain ⟨B₀, hB₀, β₀, ⟨c⟩⟩ := exists_cand hW hA hB
  obtain ⟨B₁, hB₁, γ₁, s₁⟩ := exists_sq Triangle.π₁Toπ₂ (completes_π₂ hW) hA.2.1 hB₀
    c.app₁ c.app₂ c.w₁ c.w₂
  let c₁ := c.comp γ₁
  obtain ⟨B₂, hB₂, γ₂, s₂⟩ := exists_sq Triangle.π₂Toπ₃ (completes_π₃ hW) hA.2.2.1 hB₁
    c₁.app₂ c₁.app₃ c₁.w₂ c₁.w₃
  let c₂ := c₁.comp γ₂
  obtain ⟨B₃, hB₃, γ₃, s₃⟩ := exists_sq Triangle.π₃Toπ₁ (completes_shift hW completes_π₁ 1)
    hA.2.2.2 hB₂ c₂.app₃ (c₂.app₁⟦(1 : ℤ)⟧') c₂.w₃
    (((shiftFunctor C (1 : ℤ)).map_comp _ _).symm.trans
      (congrArg (shiftFunctor C (1 : ℤ)).map c₂.w₁))
  exact ⟨B₃, hB₃, ⟨Cand.toHom (c₂.comp γ₃)
      (comp_sq Triangle.π₁Toπ₂ c₂.app₁ c₂.app₂ γ₃.right
        (comp_sq Triangle.π₁Toπ₂ c₁.app₁ c₁.app₂ γ₂.right s₁))
      (comp_sq Triangle.π₂Toπ₃ c₂.app₂ c₂.app₃ γ₃.right s₂)
      (by rw [Cand.comp_app₁_shift]; exact s₃)⟩,
    ⟨β₀ ≫ γ₁ ≫ γ₂ ≫ γ₃⟩⟩

/-- Two parallel morphisms of the index category are equalized by a further morphism. -/
private lemma exists_coeq (hW : W.IsSaturated) {T : Triangle C} {A B : Under T}
    (hA : objProp W T A) (hB : objProp W T B) (f g : A ⟶ B) :
    ∃ (Z : Under T) (_ : objProp W T Z) (β : B ⟶ Z), f ≫ β = g ≫ β := by
  obtain ⟨Z₁, hZ₁, β₁, q₁⟩ := exists_equalize completes_π₁ hA.2.1 hB f g
  obtain ⟨Z₂, hZ₂, β₂, q₂⟩ :=
    exists_equalize (completes_π₂ hW) hA.2.2.1 hZ₁ (f ≫ β₁) (g ≫ β₁)
  obtain ⟨Z₃, hZ₃, β₃, q₃⟩ :=
    exists_equalize (completes_π₃ hW) hA.2.2.2 hZ₂ ((f ≫ β₁) ≫ β₂) ((g ≫ β₁) ≫ β₂)
  refine ⟨Z₃, hZ₃, β₁ ≫ β₂ ≫ β₃, ?_⟩
  simp only [← Category.assoc]
  exact CategoryTheory.Under.UnderMorphism.ext (Triangle.hom_ext _ _
    (map_right_congr β₃ (map_right_congr β₂ q₁)) (map_right_congr β₃ q₂) q₃)

omit [W.IsCompatibleWithTriangulation] in
/-- The component functor at a vertex with `Completes` is cofinal. -/
private lemma final_component {T : Triangle C} (hT : T ∈ distTriang C)
    {ℐ : ObjectProperty (Under T)} (hℐ : ∀ A : Under T, ℐ A ↔ objProp W T A)
    [IsFilteredOrEmpty ℐ.FullSubcategory] {π : Triangle C ⥤ C} (hπ : Completes W π)
    (hP : ∀ A : ℐ.FullSubcategory, W (π.map A.obj.hom)) :
    (MorphismProperty.Comma.lift (ℐ.ι ⋙ CategoryTheory.Under.post π) hP
      (fun _ ↦ trivial) (fun _ ↦ trivial) :
        ℐ.FullSubcategory ⥤ W.Under ⊤ (π.obj T)).Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun d ↦ ?_) (fun {d c} s s' ↦ ?_)
  · obtain ⟨S, hS, φ, u, hu, h₁, h₂, h₃⟩ := hπ T hT d.right d.hom d.prop
    exact ⟨⟨CategoryTheory.Under.mk φ, (hℐ _).2 ⟨hS, h₁, h₂, h₃⟩⟩,
      ⟨MorphismProperty.Under.homMk u hu⟩⟩
  · have key : d.hom ≫ s.right = d.hom ≫ s'.right := by
      rw [MorphismProperty.Under.w, MorphismProperty.Under.w]
    obtain ⟨Z, hZ, β, hβ⟩ := exists_extension_comp_eq hπ ((hℐ _).1 c.2) s.right s'.right
      d.hom d.prop key
    exact ⟨⟨Z, (hℐ _).2 hZ⟩, ObjectProperty.homMk β, MorphismProperty.Under.Hom.ext hβ⟩

end Objects

end Index

section IndexMain

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `W` be a saturated multiplicative system compatible with the triangulation, and let `T` be a
distinguished triangle. The category `ℐ` of morphisms with components in `W` from `T` to
distinguished triangles is filtered. Its three functors to the categories of morphisms of `W` out of
the vertices of `T` are cofinal. -/
@[stacks 05R9, sga "4 XVII 1.2.2.1"]
theorem CategoryTheory.MorphismProperty.IsSaturated.isFiltered_and_final_component
    {W : MorphismProperty C} (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation]
    {T : Triangle C} (hT : T ∈ distTriang C) (ℐ : ObjectProperty (Under T))
    (hℐ : ∀ A : Under T, ℐ A ↔
      A.right ∈ distTriang C ∧ W A.hom.hom₁ ∧ W A.hom.hom₂ ∧ W A.hom.hom₃) :
    IsFiltered ℐ.FullSubcategory ∧
      (MorphismProperty.Comma.lift (ℐ.ι ⋙ Under.post Triangle.π₁)
        (fun A ↦ ((hℐ _).1 A.2).2.1) (fun _ ↦ trivial) (fun _ ↦ trivial) :
          ℐ.FullSubcategory ⥤ W.Under ⊤ T.obj₁).Final ∧
      (MorphismProperty.Comma.lift (ℐ.ι ⋙ Under.post Triangle.π₂)
        (fun A ↦ ((hℐ _).1 A.2).2.2.1) (fun _ ↦ trivial) (fun _ ↦ trivial) :
          ℐ.FullSubcategory ⥤ W.Under ⊤ T.obj₂).Final ∧
      (MorphismProperty.Comma.lift (ℐ.ι ⋙ Under.post Triangle.π₃)
        (fun A ↦ ((hℐ _).1 A.2).2.2.2) (fun _ ↦ trivial) (fun _ ↦ trivial) :
          ℐ.FullSubcategory ⥤ W.Under ⊤ T.obj₃).Final := by
  have := hW.hasLeftCalculusOfFractions
  have := hW.isMultiplicative
  have : IsFilteredOrEmpty ℐ.FullSubcategory := by
    constructor
    · intro X Y
      obtain ⟨Z, hZ, ⟨α⟩, ⟨β⟩⟩ := exists_cocone hW ((hℐ _).1 X.2) ((hℐ _).1 Y.2)
      exact ⟨⟨Z, (hℐ _).2 hZ⟩, ObjectProperty.homMk α, ObjectProperty.homMk β, trivial⟩
    · intro X Y f g
      obtain ⟨Z, hZ, β, hβ⟩ := exists_coeq hW ((hℐ _).1 X.2) ((hℐ _).1 Y.2) f.hom g.hom
      exact ⟨⟨Z, (hℐ _).2 hZ⟩, ObjectProperty.homMk β, ObjectProperty.hom_ext _ hβ⟩
  exact ⟨{ nonempty := ⟨⟨CategoryTheory.Under.mk (𝟙 T),
      (hℐ _).2 ⟨hT, W.id_mem _, W.id_mem _, W.id_mem _⟩⟩⟩ },
    final_component hT hℐ completes_π₁ _,
    final_component hT hℐ (completes_π₂ hW) _,
    final_component hT hℐ (completes_π₃ hW) _⟩

end IndexMain

end
