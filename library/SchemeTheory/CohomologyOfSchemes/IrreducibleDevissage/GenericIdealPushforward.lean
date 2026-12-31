/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/GenericIdealPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericIdealCoproduct

/-!
# Sums of an ideal of an integral closed subscheme in a coherent module

Let `i : Z ⟶ X` be a closed immersion of locally Noetherian schemes.

## Main definitions

* `DCAG.ClosedImmersion.pushforwardOpen`: the largest open of `X` with preimage in a given open of
  `Z`.

## Main results

* `DCAG.ClosedImmersion.exists_coherent_pushforward_iso`: a coherent module annihilated by the ideal
  of `Z` is the direct image of a coherent module.
* `DCAG.ClosedImmersion.exists_idealCoproduct_pushforward_mono_isIso_near_genericPoint`: a coherent
  module whose stalk at the generic point of `Z` is annihilated by the maximal ideal contains the
  direct image of a sum of copies of an ideal of `Z`, with equality near this point.

## References

* [Stacks Project, Tag 087T](https://stacks.math.columbia.edu/tag/087T)
* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IntegralReduction (isIso_restrictFunctor_map_of_forall_app
  isIso_app_of_isIso_restrictFunctor_map)

universe u

namespace DCAG.ClosedImmersion

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {Z X : Scheme.{u}}

/-! ### Isomorphisms over an open, under direct image -/

/-- A homomorphism which is an isomorphism on an open is an isomorphism on every smaller open. -/
theorem isIso_restrictFunctor_map_of_le {F G : X.Modules} (f : F ⟶ G) {U V : X.Opens}
    (h : V ≤ U) (hf : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map f) :=
  isIso_restrictFunctor_map_of_forall_app f V fun W hW =>
    isIso_app_of_isIso_restrictFunctor_map f U hf W (hW.trans h)

/-- If `f` is an isomorphism on the open `V` of `Z`, then `i_* f` is an isomorphism on every open of
`X` with preimage in `V`. -/
theorem isIso_restrictFunctor_map_pushforward (i : Z ⟶ X) {F G : Z.Modules} (f : F ⟶ G)
    (VZ : Z.Opens) (hf : IsIso ((Scheme.Modules.restrictFunctor VZ.ι).map f))
    (V : X.Opens) (hV : i ⁻¹ᵁ V ≤ VZ) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map
      ((Scheme.Modules.pushforward i).map f)) := by
  refine isIso_restrictFunctor_map_of_forall_app _ V fun W hW => ?_
  have h : ((Scheme.Modules.pushforward i).map f).app W = f.app (i ⁻¹ᵁ W) := rfl
  rw [h]
  exact isIso_app_of_isIso_restrictFunctor_map f VZ hf (i ⁻¹ᵁ W)
    ((i.preimage_mono hW).trans hV)

/-! ### An open of the ambient scheme cut out by an open of the closed subscheme -/

/-- The largest open of `X` with preimage in the open `VZ` of `Z`. -/
def pushforwardOpen (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] (VZ : Z.Opens) :
    X.Opens :=
  ⟨(i.base '' (VZ : Set Z)ᶜ)ᶜ,
    (i.isClosedEmbedding.isClosedMap _ VZ.isOpen.isClosed_compl).isOpen_compl⟩

/-- The image of a point of `VZ` is in `pushforwardOpen i VZ`. -/
theorem mem_pushforwardOpen (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] (VZ : Z.Opens)
    {z : Z} (hz : z ∈ VZ) : i.base z ∈ pushforwardOpen i VZ := by
  rintro ⟨w, hw, he⟩
  exact hw (i.isClosedEmbedding.injective he ▸ hz)

/-- The preimage of `pushforwardOpen i VZ` is contained in `VZ`. -/
theorem preimage_pushforwardOpen_le (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (VZ : Z.Opens) : i ⁻¹ᵁ pushforwardOpen i VZ ≤ VZ := by
  intro z hz
  by_contra hn
  exact hz ⟨z, hn, rfl⟩

/-! ### Writing an annihilated coherent module as a direct image -/

/-- **Stacks 087T.** A coherent module annihilated by the ideal of a closed subscheme `Z` is the
direct image of a coherent module on `Z`. -/
theorem exists_coherent_pushforward_iso (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    (N : X.Modules) [N.IsCoherent] (hN : AnnihilatedByKer i N) :
    ∃ G : Z.Modules, G.IsCoherent ∧
      Nonempty ((Scheme.Modules.pushforward i).obj G ≅ N) := by
  let N' : (coherentAnnihilatedByKer i).FullSubcategory := ⟨N, ⟨inferInstance, hN⟩⟩
  let G₀ := (pushforwardCoh i).objPreimage N'
  exact ⟨G₀.obj, G₀.property,
    ⟨((coherentAnnihilatedByKer i).ι).mapIso ((pushforwardCoh i).objObjPreimageIso N')⟩⟩

/-! ### The direct image of a submodule that agrees near the generic point -/

/-- Let `A ⊆ F` be a submodule annihilated by the ideal of `Z`, equal to `F` on a neighbourhood of
`i ξ`, with an isomorphism `i_* G ≅ A`, and let `β : B ⟶ G` be a monomorphism which is an
isomorphism on a neighbourhood of `ξ`. Then the composite `i_* B ⟶ F` is a monomorphism and an
isomorphism on a neighbourhood of `i ξ`. -/
private theorem exists_mono_isIso_near_pushforward (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i]
    {ξ : Z} {F : X.Modules} (A : F.Submodule) {Uξ : X.Opens} (hUξ : i.base ξ ∈ Uξ)
    (hAiso : IsIso ((Scheme.Modules.restrictFunctor Uξ.ι).map A.ι)) {G B : Z.Modules}
    (eG : (Scheme.Modules.pushforward i).obj G ≅ A.toSheafOfModules) (β : B ⟶ G) (hβmono : Mono β)
    {VZ : Z.Opens} (hξVZ : ξ ∈ VZ) (hβiso : IsIso ((Scheme.Modules.restrictFunctor VZ.ι).map β)) :
    ∃ φ : (Scheme.Modules.pushforward i).obj B ⟶ F, Mono φ ∧ ∃ U : X.Opens, i.base ξ ∈ U ∧
      IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) := by
  have hmβ : Mono ((Scheme.Modules.pushforward i).map β) :=
    @Functor.map_mono _ _ _ _ (Scheme.Modules.pushforward i) inferInstance _ _ β hβmono
  have hmG : Mono eG.hom := mono_of_mono_fac eG.hom_inv_id
  have hmA : Mono A.ι := inferInstance
  refine ⟨(Scheme.Modules.pushforward i).map β ≫ eG.hom ≫ A.ι, ?_, ?_⟩
  · exact @mono_comp _ _ _ _ _ ((Scheme.Modules.pushforward i).map β) hmβ (eG.hom ≫ A.ι)
      (@mono_comp _ _ _ _ _ eG.hom hmG A.ι hmA)
  -- invertibility near `i ξ`
  refine ⟨Uξ ⊓ pushforwardOpen i VZ, ⟨hUξ, mem_pushforwardOpen i VZ hξVZ⟩, ?_⟩
  let R := Scheme.Modules.restrictFunctor (Uξ ⊓ pushforwardOpen i VZ).ι
  have h1 : IsIso (R.map ((Scheme.Modules.pushforward i).map β)) :=
    isIso_restrictFunctor_map_pushforward i β VZ hβiso _
      ((i.preimage_mono inf_le_right).trans (preimage_pushforwardOpen_le i VZ))
  have h2 : IsIso (R.map eG.hom) := inferInstanceAs (IsIso (R.mapIso eG).hom)
  have h3 : IsIso (R.map A.ι) := isIso_restrictFunctor_map_of_le A.ι inf_le_left hAiso
  have h23 : IsIso (R.map (eG.hom ≫ A.ι)) :=
    (Functor.map_comp R eG.hom A.ι).symm ▸ IsIso.comp_isIso' h2 h3
  exact (Functor.map_comp R ((Scheme.Modules.pushforward i).map β) (eG.hom ≫ A.ι)).symm ▸
    IsIso.comp_isIso' h1 h23

/-! ### Direct images of ideals in a coherent module -/

open DCAG.AlgebraicGeometry.IrreducibleDevissage in
/-- Let `X` be a Noetherian scheme, `i : Z ⟶ X` a closed immersion of an integral scheme with
generic point `ξ`, and `F` a coherent module whose stalk at `i ξ` is annihilated by the maximal
ideal. There are an `r`, a coherent ideal `I` of `Z`, and a monomorphism `i_*(I^{⊕ r}) ⟶ F` which is
an isomorphism on a neighbourhood of `i ξ` ([Stacks, Tag 01YE]). -/
@[stacks 01YE]
theorem exists_idealCoproduct_pushforward_mono_isIso_near_genericPoint
    [AlgebraicGeometry.IsNoetherian X] (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsIntegral Z]
    (ξ : Z) (hξ : IsGenericPoint ξ (Set.univ : Set Z))
    (F : X.Modules) [F.IsCoherent] (hF : StalkKilledByMaximalIdeal F (i ξ)) :
    ∃ (r : ℕ) (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      I.toSheafOfModules.IsCoherent ∧
      ((Scheme.Modules.pushforward i).obj
        (∐ fun _ : Fin r => I.toSheafOfModules)).IsCoherent ∧
      ∃ φ : (Scheme.Modules.pushforward i).obj
          (∐ fun _ : Fin r => I.toSheafOfModules) ⟶ F,
        Mono φ ∧ ∃ U : X.Opens, i ξ ∈ U ∧
          IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ) := by
  have hZln : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have hZqc : QuasiCompact i := inferInstance
  have hZcs : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace i
  have hZn : AlgebraicGeometry.IsNoetherian Z := { toIsLocallyNoetherian := hZln }
  obtain ⟨A, hAcoh, hAkill, Uξ, hUξ, hAiso⟩ :=
    exists_coherent_annihilator_submodule_isIso_near_of_isLocallyNoetherian i ξ hξ F hF
  obtain ⟨G, hG, ⟨eG⟩⟩ := exists_coherent_pushforward_iso i A.toSheafOfModules hAkill
  obtain ⟨r, I, hI, β, hβ, V, hξV, hβiso⟩ :=
    exists_idealCoproduct_mono_isIso_near_genericPoint G ξ hξ
  have : _root_.SheafOfModules.IsCoherent (∐ fun _ : Fin r => I.toSheafOfModules : Z.Modules) :=
    DCAG.SheafOfModules.isCoherent_sigma _ fun _ => hI
  exact ⟨r, I, hI,
    DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i _,
    exists_mono_isIso_near_pushforward i A hUξ hAiso eG β hβ hξV hβiso⟩

end DCAG.ClosedImmersion

end
