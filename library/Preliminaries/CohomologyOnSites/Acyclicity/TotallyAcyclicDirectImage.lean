/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.Hypercoverings.Sites.CechNerveHomology
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
import Preliminaries.Tags.StacksAttribute

/-!
# A totally acyclic sheaf of modules is acyclic for a direct image

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi and let `N` be a sheaf of
`O_C`-modules whose underlying abelian sheaf is totally acyclic in the sense of Stacks 072Y:
its cohomology over every sheaf of sets on `C` vanishes in positive degrees. Then `N` is right
acyclic for the direct image `f_* : Mod(O_C) ⥤ Mod(O_D)`. This is part (4) of Stacks 0731, the
companion of part (3) — right acyclicity for global sections — proved in
`library/Preliminaries/CohomologyOnSites/Acyclicity/TotallyAcyclicGlobalSections.lean`.

The source proves part (4) by replacing the morphism of ringed topoi by a morphism of ringed
sites and reading off the description of the higher direct images. The proof given here is a
different one, which stays inside the topos: the totally acyclic modules form a class *adapted*
to `f_*` in the sense of Stacks 05T8, and Stacks 05T8 says that every object of an adapted class
is acyclic. Of the three conditions of that criterion,

* every module embeds in a totally acyclic one, because an injective module is totally acyclic
  (`isTotallyAcyclic_of_injective`, which is the first step of the proof of Stacks 072Z read on
  the identity morphism);
* total acyclicity passes from the kernel and the middle term of a short exact sequence to its
  quotient (`isTotallyAcyclic_of_shortExact`), by the covariant long exact sequence of `Ext`;
* and the direct image of such a short exact sequence is again short exact. Left exactness of
  `f_*` is the adjunction `f^* ⊣ f_*` of Stacks 03D7, and the quotient map stays epimorphic
  because the sequence *splits* after passing to the underlying sheaves of sets
  (`splitEpi_moduleSheafFunctor`): a splitting is a map out of the third term, i.e. — through
  the free abelian sheaf adjunction — a map out of the free abelian sheaf it generates, and
  total acyclicity of the kernel makes `Ext^1` out of that free abelian sheaf vanish, so the map
  lifts. Every functor preserves split epimorphisms.

## Main results

* `DCAG.Cohomology.hasRightDerivedFunctor_pushforwardModules`: the direct image of modules has
  a right derived functor, from the enough injectives of the source category.

## Implementation notes

The two ringed topoi have all of their universes equal, as in the source of Stacks 072Z. The
reason is twofold: `ModuleSheafCohomology.ext_eq_zero_of_isTorsionFree`, the `Ext`-vanishing
which makes an injective module totally acyclic, is available only for a small site with its
sheaves valued in the same universe; and the abelian structure of `SheafOfModules.{w} R` for
`R` a sheaf of rings on a site with object universe `u` and morphism universe `v` requires
`w = max u v w`. The universe of the `Ext`-groups witnessing total acyclicity stays
independent, as it is in `DCAG.Cohomology.IsTotallyAcyclic`; it is changed to the sheaf
universe with `Abelian.Ext.chgUniv` where the torsion-free vanishing needs it.

Right acyclicity is obtained from the adapted-class criterion of Stacks 05T8
(`CategoryTheory.Functor.le_rightAcyclic`) rather than from an injective resolution, so no
comparison of the two models of the higher right derived functors intervenes.

Enough injectives for sheaves of modules is proved, not assumed: `SheafOfModules.{u} R` on a
small site is Grothendieck abelian (Mathlib's `SheafOfModules.instIsGrothendieckAbelian`,
generalized to independent universes by `SheafOfModules.isGrothendieckAbelian_of_univLE`) and a
Grothendieck abelian category has enough injectives. The same holds for injective resolutions of
the abelian sheaves, through `Sheaf.instIsGrothendieckAbelian`. That is what produces the
embedding of a module in an injective — hence in a totally acyclic — one, which is the first
condition of Stacks 05T8, and also the `HasRightDerivedFunctor` instance that stating
`Functor.rightAcyclic` requires. So the only hypothesis on the module is the total acyclicity
the source assumes.

The underlying sheaf of sets of a direct image of modules *is* the direct image of the
underlying sheaf of sets — `DCAG.Sheaves.RingedToposModules.moduleSheaf_pushforwardModules`
is `rfl` — and the same holds for the two functors, so the split epimorphism produced on the
source topos is carried to the target by `CategoryTheory.SplitEpi.map` with no comparison
isomorphism to insert. Epimorphy is brought back to sheaves of modules by
`CategoryTheory.Sheaf.moduleSheafFunctor` reflecting epimorphisms.

## References

* [Stacks Project, Lemma 21.14.3 (Tag 0731)](https://stacks.math.columbia.edu/tag/0731)
* [Stacks Project, Lemma 21.13.3 (Tag 072Z)](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Lemma 13.15.6 (Tag 05T8)](https://stacks.math.columbia.edu/tag/05T8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules (pushforwardModules)

universe x u

namespace DCAG.Cohomology

/-! ### Dévissage for `Ext` out of a fixed object -/

/-- The kernel and the middle term of a short exact sequence control the quotient: if `Ext` out
of `T` vanishes in degree `n + 1` on the kernel and in degree `n` on the middle term, then it
vanishes in degree `n` on the quotient. This is the covariant long exact sequence of `Ext`. -/
private lemma subsingleton_ext_of_shortExact {A : Type*} [Category A] [Abelian A] [HasExt.{x} A]
    (T : A) {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ)
    (h₁ : Subsingleton (Ext.{x} T S.X₁ (n + 1)))
    (h₂ : Subsingleton (Ext.{x} T S.X₂ n)) :
    Subsingleton (Ext.{x} T S.X₃ n) := by
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ T hS e rfl (h₁.elim _ _)
  rw [← hy, h₂.elim y 0, Ext.zero_comp]

/-- A map into the quotient of a short exact sequence lifts to the middle term as soon as `Ext`
out of its source vanishes in degree one on the kernel: the obstruction to lifting is the image
of the map under the connecting map of the covariant long exact sequence. -/
private lemma exists_lift_of_shortExact {A : Type*} [Category A] [Abelian A] [HasExt.{x} A]
    (T : A) {S : ShortComplex A} (hS : S.ShortExact)
    (h₁ : Subsingleton (Ext.{x} T S.X₁ 1)) (φ : T ⟶ S.X₃) :
    ∃ ψ : T ⟶ S.X₂, ψ ≫ S.g = φ := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ T hS (Ext.mk₀ φ) (zero_add 1) (h₁.elim _ _)
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective T S.X₂).2 y
  exact ⟨ψ, (Ext.mk₀_bijective T S.X₃).1 (by rwa [← Ext.mk₀_comp_mk₀])⟩

/-! ### Part (4) of Stacks 0731 -/

section DirectImage

variable {X Y : RingedTopos.{u, u, u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasExt.{x} (Sheaf X.J AddCommGrpCat.{u})]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

omit [HasExt.{x} (Sheaf X.J AddCommGrpCat.{u})] in
/-- **The direct image of modules has a right derived functor.** Sheaves of modules on a site
have enough injectives, being a Grothendieck abelian category, so every object of `K⁺` of them
has a pointwise right derived functor for any functor out of it; speaking of right acyclicity
for `f_*` therefore needs no existence hypothesis.

The functor is passed to `HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso`
explicitly: left to unification, the same instance exhausts the heartbeat budget. -/
theorem hasRightDerivedFunctor_pushforwardModules
    [HasDerivedCategory.{u} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))] :
    ((pushforwardModules f).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh).HasRightDerivedFunctor
        (HomotopyCategory.Plus.quasiIso
          (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :=
  have := HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
    ((pushforwardModules f).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)
  inferInstance

end DirectImage

end DCAG.Cohomology

end
