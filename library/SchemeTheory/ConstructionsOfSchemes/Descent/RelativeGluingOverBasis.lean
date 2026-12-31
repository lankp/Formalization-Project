/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/RelativeGluingOverBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Relative gluing of schemes over a basis of the topology of the base

Let `S` be a scheme and `B` a basis of its topology. Given a scheme `X U` over `U` for every `U ∈
B`, and for `V ⊆ U` in `B` a morphism `X V ⟶ X U` which identifies `X V` with the part of `X U` over
`V`, compatibly with composition of inclusions, there is a scheme over `S`, unique up to unique
isomorphism, whose part over each `U ∈ B` is `X U`.

## Main definitions

* `basisCover`: the open cover of `S` by the members of a basis `B` of its topology, indexed by `B`
  itself.
* `BasisGluingData`: a gluing datum over a basis `B` of the topology of `S` [Stacks, Tag 01LH]: a
  scheme `obj U` over each `U ∈ B`, and for `V ⊆ U` in `B` a morphism `obj V ⟶ obj U` which
  identifies `obj V` with the part of `obj U` over `V`, subject to the cocycle condition for `W ⊆ V
  ⊆ U`.
* `Gluing`: a solution of the gluing problem posed by `D`: a scheme over `S` with, for each `U ∈ B`,
  a chart identifying `D.obj U` with the part lying over `U`, compatibly with the restriction
  morphisms.

## Main results

* `exists_isPullback_res_comp`: a gluing datum over a basis of the topology of `S` has a solution: a
  scheme `X` over `S` with charts identifying `D.obj U` with the part of `X` over `U`, compatibly
  with the restriction morphisms.

## References

* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-! ### The open cover by the members of a basis of the topology -/

/-- The open cover of `S` by the members of a basis `B` of its topology, indexed by `B` itself. -/
def basisCover (B : Set S.Opens) (hB : Opens.IsBasis B) : S.OpenCover where
  I₀ := B
  X U := U.1
  f U := U.1.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨V, hV, hxV, -⟩ := Opens.isBasis_iff_nbhd.mp hB (U := ⊤) (Opens.mem_top x)
    exact ⟨⟨V, hV⟩, ⟨⟨x, hxV⟩, rfl⟩⟩

/-- The index type of `basisCover B hB` is `B`. -/
@[simp]
lemma basisCover_I₀ (B : Set S.Opens) (hB : Opens.IsBasis B) :
    (basisCover B hB).I₀ = B := rfl

/-- The morphism of `basisCover B hB` indexed by `U ∈ B` is the open immersion `U ⟶ S`. -/
@[simp]
lemma basisCover_f (B : Set S.Opens) (hB : Opens.IsBasis B) (U : B) :
    (basisCover B hB).f U = U.1.ι := rfl

/-- The index type of `basisCover B hB` is ordered by inclusion of opens. -/
instance (B : Set S.Opens) (hB : Opens.IsBasis B) : Preorder (basisCover B hB).I₀ :=
  inferInstanceAs <| Preorder B

/-- The cover of `S` by the members of a basis, ordered by inclusion, is locally directed, with
transition morphisms the inclusions of opens. -/
instance (B : Set S.Opens) (hB : Opens.IsBasis B) : (basisCover B hB).LocallyDirected :=
  .ofIsBasisOpensRange (by intros; simp [basisCover]; rfl) <| by
    convert! hB
    simp [basisCover]

/-- The transition morphism of `basisCover B hB` along `U ≤ V` is the inclusion `S.homOfLE h : U ⟶
V`. -/
@[simp]
lemma basisCover_trans (B : Set S.Opens) (hB : Opens.IsBasis B) {U V : B} (h : U ≤ V) :
    (basisCover B hB).trans (homOfLE h) = S.homOfLE h := rfl

/-! ### The gluing datum -/

/-- A gluing datum over a basis `B` of the topology of `S` [Stacks, Tag 01LH]: a scheme `obj U` over
each `U ∈ B`, and for `V ⊆ U` in `B` a morphism `obj V ⟶ obj U` which identifies `obj V` with the
part of `obj U` over `V`, subject to the cocycle condition for `W ⊆ V ⊆ U`. -/
structure BasisGluingData (S : Scheme.{u}) (B : Set S.Opens) where
  /-- The scheme living over the member `U` of the basis. -/
  obj : B → Scheme.{u}
  /-- The structure morphism of `obj U`, as a morphism to `U`. -/
  proj (U : B) : obj U ⟶ (U.1 : Scheme.{u})
  /-- The restriction morphism `ρ^U_V` attached to an inclusion `V ⊆ U` of members of `B`. -/
  res {V U : B} (h : V.1 ≤ U.1) : obj V ⟶ obj U
  /-- The restriction morphism identifies `obj V` with the part of `obj U` lying over `V`. -/
  isPullback_res {V U : B} (h : V.1 ≤ U.1) :
    IsPullback (res h) (proj V) (proj U) (S.homOfLE h)
  /-- The cocycle condition: restricting from `U` to `V` and then to `W` is restricting from `U`
  to `W`. -/
  res_trans {W V U : B} (hWV : W.1 ≤ V.1) (hVU : V.1 ≤ U.1) :
    res (hWV.trans hVU) = res hWV ≫ res hVU

namespace BasisGluingData

variable {B : Set S.Opens} (D : BasisGluingData S B)

/-- The restriction morphism along the inclusion of a member of the basis into itself is the
identity. -/
lemma res_self (U : B) (h : U.1 ≤ U.1) : D.res h = 𝟙 _ := by
  have hpb : IsPullback (D.res h) (D.proj U) (D.proj U) (𝟙 (U.1 : Scheme.{u})) :=
    S.homOfLE_rfl U.1 ▸ D.isPullback_res h
  have hl : hpb.lift (𝟙 _) (D.proj U) (by simp) ≫ D.res h = 𝟙 _ := hpb.lift_fst _ _ _
  calc D.res h = (hpb.lift (𝟙 _) (D.proj U) (by simp) ≫ D.res h) ≫ D.res h := by
        rw [hl, Category.id_comp]
    _ = hpb.lift (𝟙 _) (D.proj U) (by simp) ≫ D.res h ≫ D.res h := by rw [Category.assoc]
    _ = hpb.lift (𝟙 _) (D.proj U) (by simp) ≫ D.res h := by rw [← D.res_trans h h]
    _ = 𝟙 _ := hl

/-- Each restriction morphism of a gluing datum is an open immersion. -/
instance isOpenImmersion_res {V U : B} (h : V.1 ≤ U.1) : IsOpenImmersion (D.res h) :=
  MorphismProperty.of_isPullback (D.isPullback_res h).flip inferInstance

/-- The diagram of the pieces of a gluing datum, indexed by the basis ordered by inclusion. -/
def functor (hB : Opens.IsBasis B) : (basisCover B hB).I₀ ⥤ Scheme.{u} where
  obj U := D.obj U
  map {_ _} f := D.res (leOfHom f)
  map_id U := D.res_self U _
  map_comp _ _ := D.res_trans _ _

/-- A gluing datum over a basis of the topology of `S`, read as a relative gluing datum over the
open cover of `S` by the members of that basis. -/
def relativeGluingData (hB : Opens.IsBasis B) : (basisCover B hB).RelativeGluingData where
  functor := D.functor hB
  natTrans :=
    { app := D.proj
      naturality := fun {_ _} f ↦ (D.isPullback_res (leOfHom f)).w }
  equifibered := fun {_ _} f ↦ D.isPullback_res (leOfHom f)

/-- The scheme obtained by gluing the pieces of a gluing datum over a basis. -/
def glued (hB : Opens.IsBasis B) : Scheme.{u} := (D.relativeGluingData hB).glued

/-- The structure morphism of the glued scheme. -/
def toBase (hB : Opens.IsBasis B) : D.glued hB ⟶ S := (D.relativeGluingData hB).toBase

/-- The chart of the glued scheme attached to a member of the basis. -/
def chart (hB : Opens.IsBasis B) (U : B) : D.obj U ⟶ D.glued hB :=
  colimit.ι (D.relativeGluingData hB).functor U

/-- The chart `D.obj U ⟶ D.glued hB` identifies `D.obj U`, with its structure morphism to `U`, with
the fibre product of the glued scheme and `U` over `S`. -/
lemma isPullback_proj_chart (hB : Opens.IsBasis B) (U : B) :
    IsPullback (D.proj U) (D.chart hB U) U.1.ι (D.toBase hB) :=
  (D.relativeGluingData hB).isPullback_natTrans_ι_toBase U

/-- The charts of the glued scheme are compatible with the restriction morphisms. -/
lemma res_comp_chart (hB : Opens.IsBasis B) {V U : B} (h : V.1 ≤ U.1) :
    D.res h ≫ D.chart hB U = D.chart hB V :=
  colimit.w (D.relativeGluingData hB).functor (homOfLE h)

/-! ### Solutions of the gluing problem -/

/-- A solution of the gluing problem posed by `D`: a scheme over `S` with, for each `U ∈ B`, a chart
identifying `D.obj U` with the part lying over `U`, compatibly with the restriction morphisms. -/
structure Gluing where
  /-- The underlying scheme. -/
  base : Scheme.{u}
  /-- The structure morphism to `S`. -/
  toBase : base ⟶ S
  /-- The chart attached to a member of the basis. -/
  chart (U : B) : D.obj U ⟶ base
  /-- The chart identifies `D.obj U` with the part of the solution lying over `U`. -/
  isPullback_chart (U : B) : IsPullback (D.proj U) (chart U) U.1.ι toBase
  /-- The charts are compatible with the restriction morphisms. -/
  res_comp_chart {V U : B} (h : V.1 ≤ U.1) : D.res h ≫ chart U = chart V

namespace Gluing

variable {D : BasisGluingData S B} (G : D.Gluing)

/-- Each chart of a solution of the gluing problem is an open immersion. -/
instance isOpenImmersion_chart (U : B) : IsOpenImmersion (G.chart U) :=
  MorphismProperty.of_isPullback (G.isPullback_chart U) inferInstance

/-- A point in the image of the chart attached to `U` lies over `U`. -/
lemma toBase_chart_apply (U : B) (y : D.obj U) : G.toBase ((G.chart U) y) ∈ U.1 := by
  have h : (G.chart U ≫ G.toBase) y = (D.proj U ≫ U.1.ι) y := by
    rw [← (G.isPullback_chart U).w]
  rw [Scheme.Hom.comp_apply] at h
  rw [h]
  exact (D.proj U y).2

/-- The open cover of a solution by its charts. -/
def cover (hB : Opens.IsBasis B) : G.base.OpenCover where
  I₀ := B
  X U := D.obj U
  f U := G.chart U
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun U ↦ inferInstance⟩
    obtain ⟨V, hV, hxV, -⟩ :=
      Opens.isBasis_iff_nbhd.mp hB (U := ⊤) (Opens.mem_top (G.toBase x))
    obtain ⟨y, -, hy⟩ :=
      exists_preimage_of_isPullback (G.isPullback_chart ⟨V, hV⟩) ⟨G.toBase x, hxV⟩ x rfl
    exact ⟨⟨V, hV⟩, ⟨y, hy⟩⟩

/-- The index type of the cover of a solution by its charts is ordered by inclusion of opens. -/
instance (hB : Opens.IsBasis B) : Preorder (G.cover hB).I₀ := inferInstanceAs <| Preorder B

/-- A point of the intersection of two charts comes from the chart of a member of the basis
contained in both. -/
lemma exists_lift_res_eq (hB : Opens.IsBasis B) (i j : B)
    (x : (pullback (G.chart i) (G.chart j)).carrier) :
    ∃ (W : B) (h₁ : W.1 ≤ i.1) (h₂ : W.1 ≤ j.1) (y : D.obj W),
      pullback.lift (D.res h₁) (D.res h₂)
        (by rw [G.res_comp_chart, G.res_comp_chart]) y = x := by
  have hcond : G.chart i (pullback.fst (G.chart i) (G.chart j) x)
      = G.chart j (pullback.snd (G.chart i) (G.chart j) x) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hmeet : G.toBase (G.chart i (pullback.fst (G.chart i) (G.chart j) x)) ∈ i.1 ⊓ j.1 := by
    refine ⟨G.toBase_chart_apply i _, ?_⟩
    rw [hcond]
    exact G.toBase_chart_apply j _
  obtain ⟨W, hW, hxW, hWle⟩ := Opens.isBasis_iff_nbhd.mp hB hmeet
  obtain ⟨y, -, hy⟩ :=
    exists_preimage_of_isPullback (G.isPullback_chart ⟨W, hW⟩) ⟨_, hxW⟩
      (G.chart i (pullback.fst (G.chart i) (G.chart j) x)) rfl
  refine ⟨⟨W, hW⟩, le_trans hWle inf_le_left, le_trans hWle inf_le_right, y, ?_⟩
  apply (pullback.snd (G.chart i) (G.chart j)).injective
  rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
  apply (G.chart j).injective
  rw [← Scheme.Hom.comp_apply, G.res_comp_chart, hy, hcond]

/-- The cover of a solution by its charts, ordered by inclusion, is locally directed, with
transition morphisms the restriction morphisms of `D`. -/
instance (hB : Opens.IsBasis B) : (G.cover hB).LocallyDirected where
  trans {_ _} hij := D.res (leOfHom hij)
  trans_id U := D.res_self U _
  trans_comp _ _ := D.res_trans _ _
  w {_ _} hij := G.res_comp_chart (leOfHom hij)
  property_trans {_ _} hij := D.isOpenImmersion_res (leOfHom hij)
  directed {i j} x := by
    obtain ⟨W, h₁, h₂, y, hy⟩ := G.exists_lift_res_eq hB i j x
    exact ⟨W, homOfLE h₁, homOfLE h₂, y, hy⟩

/-- Two morphisms out of a solution agree if they agree after composition with every chart. -/
lemma hom_ext (hB : Opens.IsBasis B) {T : Scheme.{u}} {a b : G.base ⟶ T}
    (h : ∀ U : B, G.chart U ≫ a = G.chart U ≫ b) : a = b :=
  (G.cover hB).hom_ext a b h

/-- The comparison morphism from one solution of a gluing problem to another, obtained by gluing the
charts of the target along the cover of the source by its charts. -/
def desc (hB : Opens.IsBasis B) (G' : D.Gluing) : G.base ⟶ G'.base :=
  (G.cover hB).glueMorphismsOfLocallyDirected G'.chart
    fun {_ _} hij ↦ G'.res_comp_chart (leOfHom hij)

/-- The comparison morphism `G.desc hB G'` carries each chart of `G` to the corresponding chart of
`G'`. -/
@[reassoc (attr := simp)]
lemma chart_comp_desc (hB : Opens.IsBasis B) (G' : D.Gluing) (U : B) :
    G.chart U ≫ G.desc hB G' = G'.chart U :=
  (G.cover hB).map_glueMorphismsOfLocallyDirected G'.chart
    (fun {_ _} hij ↦ G'.res_comp_chart (leOfHom hij)) U

/-- The comparison morphism between two solutions is a morphism over `S`. -/
lemma desc_comp_toBase (hB : Opens.IsBasis B) (G' : D.Gluing) :
    G.desc hB G' ≫ G'.toBase = G.toBase :=
  G.hom_ext hB fun U ↦ by
    rw [← Category.assoc, chart_comp_desc, ← (G'.isPullback_chart U).w,
      ← (G.isPullback_chart U).w]

/-- Two solutions of the same gluing problem are isomorphic over the base. -/
def isoOfGluing (hB : Opens.IsBasis B) (G' : D.Gluing) : G.base ≅ G'.base where
  hom := G.desc hB G'
  inv := G'.desc hB G
  hom_inv_id := G.hom_ext hB fun U ↦ by
    rw [← Category.assoc, chart_comp_desc, chart_comp_desc, Category.comp_id]
  inv_hom_id := G'.hom_ext hB fun U ↦ by
    rw [← Category.assoc, chart_comp_desc, chart_comp_desc, Category.comp_id]

/-- Between two solutions of a gluing problem there is exactly one isomorphism over the base
compatible with the charts. -/
theorem existsUnique_isoOfGluing (hB : Opens.IsBasis B) (G' : D.Gluing) :
    ∃! e : G.base ≅ G'.base,
      (∀ U : B, G.chart U ≫ e.hom = G'.chart U) ∧ e.hom ≫ G'.toBase = G.toBase :=
  ⟨G.isoOfGluing hB G', ⟨G.chart_comp_desc hB G', G.desc_comp_toBase hB G'⟩,
    fun _ he ↦ Iso.ext <| G.hom_ext hB fun U ↦ (he.1 U).trans (G.chart_comp_desc hB G' U).symm⟩

end Gluing

/-! ### Existence and uniqueness of the glued scheme -/

/-- [Stacks, Tag 01LH] A gluing datum over a basis of the topology of `S` has a solution: a scheme
`X` over `S` with charts identifying `D.obj U` with the part of `X` over `U`, compatibly with the
restriction morphisms. -/
@[stacks 01LH "existence"]
theorem exists_isPullback_res_comp (hB : Opens.IsBasis B) (D : BasisGluingData S B) :
    ∃ (X : Scheme.{u}) (f : X ⟶ S) (i : ∀ U : B, D.obj U ⟶ X),
      (∀ U : B, IsPullback (D.proj U) (i U) U.1.ι f) ∧
        ∀ {V U : B} (h : V.1 ≤ U.1), D.res h ≫ i U = i V :=
  ⟨D.glued hB, D.toBase hB, D.chart hB, D.isPullback_proj_chart hB,
    fun h ↦ D.res_comp_chart hB h⟩

end BasisGluingData

end AlgebraicGeometry.Scheme

end
