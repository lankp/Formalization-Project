/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorMonoidalPureTensors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafUnitSections
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# Sections of tensor products are locally sums of pure tensors

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct TopologicalSpace Opposite

universe u

noncomputable section

namespace DCAG.SheafOfModules.TensorUnit

/-- The monoidal structure on sheaves of modules over a ringed space. -/
local instance monoidalModOfRingedSpace (Y : AlgebraicGeometry.RingedSpace.{u, u}) :
    MonoidalCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) :=
  SheafOfModules.monoidalCategorySheafTensor Y.sheaf

variable (X : AlgebraicGeometry.RingedSpace.{u, u})
  (F G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf))

/-- A section of `F ⊗ G` is, on a covering sieve, a finite sum of sections `a ⊗ b`. -/
theorem exists_sieve_sum_monoidalTensorSection (U : Opens X.carrier)
    (t : (F ⊗ G).val.obj (op U)) :
    ∃ S : Sieve U, S ∈ DCAG.SheafOfModules.TensorStalkRingedSpace.JX X U ∧
      ∀ ⦃V : Opens X.carrier⦄ (k : V ⟶ U), S.arrows k →
        ∃ (n : ℕ) (a : Fin n → F.val.obj (op V)) (b : Fin n → G.val.obj (op V)),
          (F ⊗ G).val.map k.op t =
            ∑ j, DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G (op V)
              (a j ⊗ₜ[X.presheaf.obj (op V)] b j) :=
  exists_sieve_sum_toTensorSheafSection X F G U t

/-- A section of `F ⊗ G` is, near each point, a finite sum of sections `a ⊗ b`. -/
theorem exists_nhd_sum_monoidalTensorSection (U : Opens X.carrier)
    (t : (F ⊗ G).val.obj (op U)) (x : X.carrier) (hx : x ∈ U) :
    ∃ (V : Opens X.carrier) (hVU : V ≤ U), x ∈ V ∧
      ∃ (n : ℕ) (a : Fin n → F.val.obj (op V)) (b : Fin n → G.val.obj (op V)),
        (F ⊗ G).val.map (homOfLE hVU).op t =
          ∑ j, DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G (op V)
            (a j ⊗ₜ[X.presheaf.obj (op V)] b j) := by
  obtain ⟨S, hS, hsum⟩ := exists_sieve_sum_monoidalTensorSection X F G U t
  obtain ⟨V, k, hk, hxV⟩ := (Opens.mem_grothendieckTopology _).mp hS x hx
  obtain ⟨n, a, b, hab⟩ := hsum k hk
  exact ⟨V, leOfHom k, hxV, n, a, b, by rwa [Subsingleton.elim (homOfLE (leOfHom k)) k]⟩

end DCAG.SheafOfModules.TensorUnit
