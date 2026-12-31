/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RingedSpace/IdealSheafGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.DegreeOne
public import Preliminaries.Tags.StacksAttribute

/-!
# The structure sheaf of a ringed space as a module

## Main definitions

* `DCAG.RingedSpace.structureSheafModule`: the structure sheaf as a module over itself. Its
  submodules are the ideal sheaves.

## References

* [Stacks Project, Tag 067N](https://stacks.math.columbia.edu/tag/067N), part (1).
* [Stacks Project, Tag 063H](https://stacks.math.columbia.edu/tag/063H), the characterisation of
  quasi-regular ideal sheaves whose proof this comparison feeds.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry RingTheory.Sequence

universe u

namespace DCAG.RingedSpace

/-- The structure sheaf as a rank-one sheaf of modules over itself. -/
noncomputable abbrev structureSheafModule (X : RingedSpace.{u}) : SheafOfModules.{u}
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat.{u} RingCat.{u})).obj X.sheaf) :=
  SheafOfModules.unit _

variable {X : LocallyRingedSpace.{u}}
  (J : (structureSheafModule X.toRingedSpace).Submodule)

/-- The set of germs at `x` of sections of an ideal subsheaf. -/
def germSet (x : X) : Set (X.presheaf.stalk x) :=
  {a | ∃ (U : Opens X) (hx : x ∈ U) (s : X.presheaf.obj (op U)),
    s ∈ J.obj (op U) ∧ X.presheaf.germ U x hx s = a}

/-- The stalk at `x` of an ideal subsheaf of the structure sheaf. -/
noncomputable def stalkIdeal (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.span (germSet J x)

/-- The restriction of a section of an ideal subsheaf is again a section of it. -/
lemma restrict_mem {U V : Opens X} (i : V ⟶ U) {s : X.presheaf.obj (op U)}
    (hs : s ∈ J.obj (op U)) : X.presheaf.map i.op s ∈ J.obj (op V) :=
  J.map_mem i.op hs

/-- The germs at `x` of the sections of an ideal subsheaf form an ideal of the stalk. -/
noncomputable def germIdeal (x : X) : Ideal (X.presheaf.stalk x) where
  carrier := germSet J x
  zero_mem' := ⟨⊤, trivial, 0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro a c ⟨U, hxU, s, hs, rfl⟩ ⟨V, hxV, t, ht, rfl⟩
    have hxUV : x ∈ U ⊓ V := ⟨hxU, hxV⟩
    refine ⟨U ⊓ V, hxUV,
      X.presheaf.map (homOfLE (inf_le_left (a := U) (b := V))).op s +
        X.presheaf.map (homOfLE (inf_le_right (a := U) (b := V))).op t,
      add_mem (restrict_mem J _ hs) (restrict_mem J _ ht), by simp⟩
  smul_mem' := by
    rintro c a ⟨U, hxU, s, hs, rfl⟩
    obtain ⟨V, hxV, t, rfl⟩ := X.presheaf.exists_germ_eq c
    have hxUV : x ∈ U ⊓ V := ⟨hxU, hxV⟩
    refine ⟨U ⊓ V, hxUV,
      X.presheaf.map (homOfLE (inf_le_right (a := U) (b := V))).op t *
        X.presheaf.map (homOfLE (inf_le_left (a := U) (b := V))).op s,
      Submodule.smul_mem _ _ (restrict_mem J _ hs), by simp⟩

/-- The germs of sections of an ideal subsheaf already form an ideal, so no span is needed. -/
lemma stalkIdeal_eq_germIdeal (x : X) : stalkIdeal J x = germIdeal J x :=
  Ideal.span_eq (germIdeal J x)

/-- A germ at `x` lies in the stalk `J_x` if and only if it is the germ of a section of `J` on
some neighbourhood of `x`. -/
lemma mem_stalkIdeal_iff {x : X} {a : X.presheaf.stalk x} :
    a ∈ stalkIdeal J x ↔ ∃ (U : Opens X) (hx : x ∈ U) (s : X.presheaf.obj (op U)),
      s ∈ J.obj (op U) ∧ X.presheaf.germ U x hx s = a := by
  rw [stalkIdeal_eq_germIdeal]
  exact Iff.rfl

end DCAG.RingedSpace
