/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/Homotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedAlgebra.Abelian.Basic

/-!
# Homotopies of homomorphisms of differential graded modules

A homotopy between homomorphisms `f, g : M ⟶ N` of right differential graded modules is a map `h` of
right `A`-modules that lowers degrees by one and satisfies `f - g = d_N ∘ h + h ∘ d_M`.

## Main definitions

* `DifferentialGradedModule.Homotopy`: homotopies
* `DifferentialGradedModule.Homotopic`: the existence of a homotopy

## Main results

* `DifferentialGradedModule.Homotopy.exists_comp`: homotopies are compatible with composition

## References

* [Stacks Project, Tag 09JN](https://stacks.math.columbia.edu/tag/09JN)
* [Stacks Project, Tag 09JP](https://stacks.math.columbia.edu/tag/09JP)
-/

@[expose] public section

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
  {M N : DifferentialGradedModule.{u, v, w} A}

/-- An `A`-linear degree `-1` homotopy between homomorphisms of differential graded
`A`-modules. -/
@[stacks 09JN "homotopy between morphisms"]
structure Homotopy (f g : Hom M N) where
  /-- The underlying map of right `A`-modules. -/
  toLinearMap : M.M →ₗ[MulOpposite A.A] N.M
  /-- A homotopy lowers the grading by one. -/
  map_grading : ∀ (n : ℤ) (x : M.M), x ∈ M.grading n → toLinearMap x ∈ N.grading (n - 1)
  /-- The difference of the homomorphisms is the commutator with the differentials. -/
  homotopy_eq : ∀ x : M.M,
    f.toFun x - g.toFun x = N.d (toLinearMap x) + toLinearMap (M.d x)

/-- Two homomorphisms of differential graded modules are homotopic if a homotopy between them
exists. -/
@[stacks 09JN "homotopic morphisms"]
abbrev Homotopic (f g : Hom M N) : Prop := Nonempty (Homotopy f g)

/-- Composing a homotopy with homomorphisms of differential graded modules on either side gives
a homotopy whose underlying map is the corresponding composite. -/
@[stacks 09JP]
theorem Homotopy.exists_comp {K L : DifferentialGradedModule.{u, v, w} A} (f g : Hom L M)
    (a : Hom K L) (c : Hom M N) (h : Homotopy f g) :
    ∃ k : Homotopy (c.comp (f.comp a)) (c.comp (g.comp a)),
      ∀ x : K.M, k.toLinearMap x = c.toFun (h.toLinearMap (a.toFun x)) :=
  ⟨{ toLinearMap :=
      { toFun := fun x ↦ c.toFun (h.toLinearMap (a.toFun x))
        map_add' := by intros; simp only [map_add]
        map_smul' := by
          intro r x
          rw [show a.toFun (r • x) = r • a.toFun x from a.map_smul x (MulOpposite.unop r),
            map_smul,
            show c.toFun (r • h.toLinearMap (a.toFun x)) =
              r • c.toFun (h.toLinearMap (a.toFun x)) from
                c.map_smul _ (MulOpposite.unop r)]
          rfl }
     map_grading := by
       intro n x hx
       exact c.map_grading (n - 1) _ (h.map_grading n _ (a.map_grading n x hx))
     homotopy_eq := by
       intro x
       change c.toFun (f.toFun (a.toFun x)) - c.toFun (g.toFun (a.toFun x)) =
         N.d (c.toFun (h.toLinearMap (a.toFun x))) +
           c.toFun (h.toLinearMap (a.toFun (K.d x)))
       have hc := LinearMap.congr_fun c.map_d (h.toLinearMap (a.toFun x))
       have ha := LinearMap.congr_fun a.map_d x
       simp only [LinearMap.comp_apply] at hc ha
       rw [← map_sub, h.homotopy_eq, map_add, hc, ha] }, fun _ ↦ rfl⟩

end DifferentialGradedModule
