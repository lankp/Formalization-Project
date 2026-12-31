/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/PushforwardTerminalSectionsComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposTerminalSections

/-!
# Global sections along a composite of morphisms of topoi

For a morphism of topoi `g`, the global sections of `g_*E` are those of `E`. This bijection is
compatible with every natural transformation `τ : φ_* ⋙ ψ_* ⟶ χ_*` for morphisms of topoi `φ`, `ψ`
and `χ`.

## Main results

* `MorphismOfTopoi.hom_ext_pushforward_terminal`: two morphisms to the direct image of the
  terminal sheaf agree.
* `MorphismOfTopoi.pushforwardTerminalHomEquiv_symm_eq`: the global section of `g_*E`
  corresponding to `k` is `α ≫ g_*k` for every `α : 1 ⟶ g_*1`.
* `MorphismOfTopoi.pushforwardTerminalHomEquiv_natTrans`: the compatibility with `τ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' w'' v u v' u' v'' u''

namespace MorphismOfTopoi

section Terminal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  (g : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

/-- Two morphisms to the direct image of the terminal sheaf agree. -/
theorem hom_ext_pushforward_terminal {A : Sheaf K (Type w')}
    (m n : A ⟶ g.pushforward.obj (⊤_ (Sheaf J (Type w)))) : m = n := by
  rw [← (g.adj.homEquiv A (⊤_ (Sheaf J (Type w)))).apply_symm_apply m,
    ← (g.adj.homEquiv A (⊤_ (Sheaf J (Type w)))).apply_symm_apply n]
  exact congrArg _ (Subsingleton.elim _ _)

/-- The global section of `g_*E` that corresponds to the global section `k` of `E` is `α ≫ g_*k` for
every `α : 1 ⟶ g_*1`. -/
theorem pushforwardTerminalHomEquiv_symm_eq (E : Sheaf J (Type w))
    (k : ⊤_ (Sheaf J (Type w)) ⟶ E)
    (α : ⊤_ (Sheaf K (Type w')) ⟶ g.pushforward.obj (⊤_ (Sheaf J (Type w)))) :
    (g.pushforwardTerminalHomEquiv E).symm k = α ≫ g.pushforward.map k := by
  have h : (g.pushforwardTerminalHomEquiv E).symm k =
      g.adj.unit.app (⊤_ (Sheaf K (Type w'))) ≫
        g.pushforward.map ((inverseImageTerminalIso g).hom ≫ k) := by
    dsimp [pushforwardTerminalHomEquiv, Iso.homFromEquiv]
    rw [Adjunction.homEquiv_unit]
  rw [h, CategoryTheory.Functor.map_comp, ← Category.assoc]
  exact congrArg (fun m ↦ m ≫ g.pushforward.map k)
    (hom_ext_pushforward_terminal g _ α)

end Terminal

section Composition

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  {E : Type u''} [Category.{v''} E] {L : GrothendieckTopology E}
  (φ : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (ψ : MorphismOfTopoi (Sheaf K (Type w')) (Sheaf L (Type w'')))
  (χ : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf L (Type w'')))
  (τ : φ.pushforward ⋙ ψ.pushforward ⟶ χ.pushforward)

/-- The global section of `ψ_*φ_*F` that corresponds to `k`, followed by `τ : φ_* ⋙ ψ_* ⟶ χ_*`, is
the global section of `χ_*F` that corresponds to `k`. -/
theorem pushforwardTerminalHomEquiv_symm_comp (F : Sheaf J (Type w))
    (k : ⊤_ (Sheaf J (Type w)) ⟶ F) :
    (ψ.pushforwardTerminalHomEquiv (φ.pushforward.obj F)).symm
          ((φ.pushforwardTerminalHomEquiv F).symm k) ≫ τ.app F =
      (χ.pushforwardTerminalHomEquiv F).symm k := by
  set αφ := (φ.pushforwardTerminalHomEquiv (⊤_ (Sheaf J (Type w)))).symm (𝟙 _)
  set αψ := (ψ.pushforwardTerminalHomEquiv (⊤_ (Sheaf K (Type w')))).symm (𝟙 _)
  rw [pushforwardTerminalHomEquiv_symm_eq φ F k αφ,
    pushforwardTerminalHomEquiv_symm_eq ψ (φ.pushforward.obj F) _ αψ,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  have hnat : ψ.pushforward.map (φ.pushforward.map k) ≫ τ.app F =
      τ.app (⊤_ (Sheaf J (Type w))) ≫ χ.pushforward.map k := τ.naturality k
  simp only [hnat, pushforwardTerminalHomEquiv_symm_eq χ F k
    (αψ ≫ ψ.pushforward.map αφ ≫ τ.app (⊤_ (Sheaf J (Type w)))), Category.assoc]

/-- The global section of `F` that corresponds to a global section `c` of `ψ_*φ_*F` is the one that
corresponds to its image in `χ_*F` under `τ : φ_* ⋙ ψ_* ⟶ χ_*`. -/
theorem pushforwardTerminalHomEquiv_natTrans (F : Sheaf J (Type w))
    (c : ⊤_ (Sheaf L (Type w'')) ⟶ ψ.pushforward.obj (φ.pushforward.obj F)) :
    χ.pushforwardTerminalHomEquiv F (c ≫ τ.app F) =
      φ.pushforwardTerminalHomEquiv F
        (ψ.pushforwardTerminalHomEquiv (φ.pushforward.obj F) c) := by
  have h := pushforwardTerminalHomEquiv_symm_comp φ ψ χ τ F
    (φ.pushforwardTerminalHomEquiv F
      (ψ.pushforwardTerminalHomEquiv (φ.pushforward.obj F) c))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  rw [h, Equiv.apply_symm_apply]

end Composition

end MorphismOfTopoi
