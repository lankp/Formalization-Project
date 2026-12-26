/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Basic
import Mathlib.CategoryTheory.Triangulated.Triangulated
import FourierMukai.Tags.Attribute

/-!
# Remark 3.2: the cone and cocone triangles of a composition

This file formalizes Remark 3.2 of Lank--Pauwels, *Gluing weak
approximability along recollements*.

Given chosen cone triangles for composable morphisms `f`, `g`, and `f ≫ g`, the octahedron
axiom supplies a distinguished triangle on their cones (Remark 3.2(1)); given chosen cocone
triangles, it supplies one on their cocones (Remark 3.2(2)).

The proofs use Mathlib's rotated octahedron `Octahedron'`, whose
three input triangles have precisely the cocone orientation used in [LP26].  The chosen
constructions are noncomputable because they use the axiom of choice to select an octahedron from
`IsTriangulated.octahedron_axiom`; the final existence theorem itself is in `Prop`.

## Main definitions

* `FourierMukai.WeakApproximability.compositionCoconeTriangle`: Remark 3.2(2), chosen triangle: The
  triangle `F_f ⟶ F_gf ⟶ F_g ⟶ F_f⟦1⟧` obtained from the chosen octahedron.

## Main results

* `FourierMukai.WeakApproximability.exists_distTriang_cones_comp`: Remark 3.2(1): for composable `f`
  and `g` and chosen cone triangles for `f`, `g`, and `f ≫ g`, a distinguished triangle
  `C_f ⟶ C_gf ⟶ C_g ⟶ C_f⟦1⟧` whose second map `h` satisfies `p_gf ≫ h = p_g`.
* `FourierMukai.WeakApproximability.exists_distTriang_cocones_comp`: Remark 3.2(2), existential
  form: For composable `f : X ⟶ Y` and `g : Y ⟶ Z` and chosen cocone triangles for `f`, `g`, and
  `f ≫ g`.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]

section Cones

variable {X Y Z C_f C_g C_gf : C}
variable (f : X ⟶ Y) (g : Y ⟶ Z)
variable (u : Y ⟶ C_f) (v : C_f ⟶ X⟦(1 : ℤ)⟧)
variable (p_g : Z ⟶ C_g) (w : C_g ⟶ Y⟦(1 : ℤ)⟧)
variable (p_gf : Z ⟶ C_gf) (x : C_gf ⟶ X⟦(1 : ℤ)⟧)
variable (hf : Triangle.mk f u v ∈ distTriang C)
variable (hg : Triangle.mk g p_g w ∈ distTriang C)
variable (hgf : Triangle.mk (f ≫ g) p_gf x ∈ distTriang C)

include hf hg hgf in
/-- **Remark 3.2(1)** (`rmk:octahedraloc`).  For composable `f : X ⟶ Y` and `g : Y ⟶ Z` and
chosen distinguished triangles $X \to Y \to C_f \to X[1]$, $Y \to Z \xrightarrow{p_g} C_g \to
Y[1]$ and $X \to Z \xrightarrow{p_{gf}} C_{gf} \to X[1]$, there is a distinguished triangle
$C_f \to C_{gf} \xrightarrow{h} C_g \to C_f[1]$ with $h \circ p_{gf} = p_g$; its third map is
the composite $C_g \to Y[1] \to C_f[1]$.  This is the octahedral axiom in Mathlib's form
(`CategoryTheory.Triangulated.someOctahedron`, Stacks 05QK).

Source statement: Choose distinguished triangles $X\xrightarrow{f} Y\to C_f\to X[1]$,
$Y\xrightarrow{g} Z\xrightarrow{p_g} C_g\to Y[1]$ and $X\xrightarrow{gf}
Z\xrightarrow{p_{gf}} C_{gf}\to X[1]$. There is a distinguished triangle $C_f\to
C_{gf}\xrightarrow{h} C_g\to C_f[1]$ with $h\circ p_{gf} = p_g$.

The statement also names the third map of the triangle. -/
@[paper LP26 "rmk:octahedraloc"]
theorem exists_distTriang_cones_comp :
    ∃ (m : C_f ⟶ C_gf) (h : C_gf ⟶ C_g),
      Triangle.mk m h (w ≫ u⟦(1 : ℤ)⟧') ∈ distTriang C ∧ p_gf ≫ h = p_g := by
  let o := Triangulated.someOctahedron rfl hf hg hgf
  exact ⟨o.m₁, o.m₃, o.mem, o.comm₃⟩

end Cones

section Composition

variable {X Y Z F_f F_g F_gf : C}
variable (f : X ⟶ Y) (g : Y ⟶ Z)
variable (a : F_f ⟶ X) (b : Y ⟶ F_f⟦(1 : ℤ)⟧)
variable (c : F_g ⟶ Y) (d : Z ⟶ F_g⟦(1 : ℤ)⟧)
variable (e : F_gf ⟶ X) (k : Z ⟶ F_gf⟦(1 : ℤ)⟧)
variable (hf : Triangle.mk a f b ∈ distTriang C)
variable (hg : Triangle.mk c g d ∈ distTriang C)
variable (hgf : Triangle.mk e (f ≫ g) k ∈ distTriang C)

/-- The chosen rotated octahedron attached to three cocone triangles for
`f`, `g`, and `f ≫ g`.  Its `m₁` and `m₃` are the first two maps in the
cocone triangle of Remark 3.2(2). -/
noncomputable def compositionCoconeOctahedron :
    Octahedron' (rfl : f ≫ g = f ≫ g) hf hg hgf :=
  Triangulated.someOctahedron' rfl hf hg hgf

/-- **Remark 3.2(2), chosen triangle.**  The triangle
`F_f ⟶ F_gf ⟶ F_g ⟶ F_f⟦1⟧` obtained from the chosen octahedron.  The last
map is the composite `F_g ⟶ Y ⟶ F_f⟦1⟧` coming from the given cocone
triangles. -/
noncomputable def compositionCoconeTriangle : Triangle C :=
  (compositionCoconeOctahedron f g a b c d e k hf hg hgf).triangle

@[simp] theorem compositionCoconeTriangle_obj₁ :
    (compositionCoconeTriangle f g a b c d e k hf hg hgf).obj₁ = F_f := rfl

@[simp] theorem compositionCoconeTriangle_obj₂ :
    (compositionCoconeTriangle f g a b c d e k hf hg hgf).obj₂ = F_gf := rfl

@[simp] theorem compositionCoconeTriangle_obj₃ :
    (compositionCoconeTriangle f g a b c d e k hf hg hgf).obj₃ = F_g := rfl

/-- The constructed cocone triangle is distinguished. -/
theorem compositionCoconeTriangle_distinguished :
    compositionCoconeTriangle f g a b c d e k hf hg hgf ∈ distTriang C :=
  (compositionCoconeOctahedron f g a b c d e k hf hg hgf).mem

include f g a b c d e k hf hg hgf in
/-- **Remark 3.2(2)** (`rmk:octahedralof`), existential form.  For composable `f : X ⟶ Y` and
`g : Y ⟶ Z` and chosen cocone triangles for `f`, `g`, and `f ≫ g`, there is a
distinguished triangle `F_f ⟶ F_gf ⟶ F_g ⟶ F_f⟦1⟧`.

Source statement: Let $X\xrightarrow{f} Y\xrightarrow{g} Z$ be composable. […] Choose distinguished
triangles $F_f\to X\xrightarrow{f} Y\to F_f[1]$, $F_g\to Y\xrightarrow{g} Z\to F_g[1]$ and
$F_{gf}\to X\xrightarrow{gf} Z\to F_{gf}[1]$. There is a distinguished triangle $F_f\to F_{gf}\to
F_g\to F_f[1]$. Indeed, take the distinguished triangle $C_f\to C_{gf}\xrightarrow{h} C_g\to C_f[1]$
and shift by $[-1]$. Here we use that $F_? \cong C_?[-1]$. -/
@[paper LP26 "rmk:octahedralof"]
theorem exists_distTriang_cocones_comp :
    ∃ (p : F_f ⟶ F_gf) (q : F_gf ⟶ F_g),
      Triangle.mk p q (c ≫ b) ∈ distTriang C := by
  let o := compositionCoconeOctahedron f g a b c d e k hf hg hgf
  exact ⟨o.m₁, o.m₃, o.mem⟩

end Composition

end FourierMukai.WeakApproximability
