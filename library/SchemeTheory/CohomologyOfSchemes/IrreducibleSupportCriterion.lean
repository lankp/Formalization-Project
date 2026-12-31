/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/IrreducibleSupportCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.SchemeTheoreticSupport.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.Functoriality
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic

/-!
# Coherent modules with support in an irreducible closed subset

Let `X` be a Noetherian scheme and `Z₀` an irreducible closed subset with generic point `ξ`.

## Main results

* `DCAG.AlgebraicGeometry.IrreducibleSupportDevissage.property_of_irreducible_support`: a criterion
  for a property of coherent modules to hold for all coherent modules with support in `Z₀`.

## References

* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.CoherentDevissage
open _root_.AlgebraicGeometry.ClosedImmersionCoherentImage
  (isCoherent_ideal isCoherent_pushforward_ideal)

universe u

namespace DCAG.AlgebraicGeometry.IrreducibleSupportDevissage

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules.Hom
attribute [local instance_reducible] TopCat.Sheaf

/-- A property of coherent modules which holds for the third term of a short exact sequence if it
holds for two of the terms, and holds for some coherent module, holds for the zero module. -/
public theorem property_terminal_of_property
    (X : Scheme.{u}) (P : X.Modules → Prop)
    (hexact : ∀ (S : ShortComplex X.Modules), S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      ((P S.X₁ ∧ P S.X₂ → P S.X₃) ∧
        (P S.X₁ ∧ P S.X₃ → P S.X₂) ∧
        (P S.X₂ ∧ P S.X₃ → P S.X₁)))
    {G : X.Modules} (hG : G.IsCoherent) (hP : P G) :
    P (⊤_ X.Modules) :=
  (hexact (ShortComplex.mk (𝟙 G) (0 : G ⟶ ⊤_ X.Modules) (by simp))
    (ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi _ rfl).2 inferInstance)
      inferInstance (isZero_terminal.epi _)) hG hG isCoherent_terminal).1 ⟨hP, hP⟩

/-- Let `F ⟶ G` be a monomorphism with `F_x` nonzero and `G_x` of length one.  Then it is surjective
on the stalks at `x`. -/
private theorem stalk_surjective_of_length_eq_one {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G)
    [Mono f] (x : X)
    (hG :
      letI : Module (X.presheaf.stalk x) (G.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) G.val x
      Module.length (X.presheaf.stalk x) (G.presheaf.stalk x) = 1)
    (hF : x ∈ SheafOfModules.supp F) :
    Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab x).map
      (Scheme.Modules.Hom.mapPresheaf f)).hom) := by
  have : IsSimpleModule (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x) := Module.length_eq_one_iff.mp hG
  obtain ⟨a, ha⟩ := hF
  let g : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x →ₗ[X.presheaf.stalk x]
      TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x :=
    DCAG.Modules.stalkLinearMap (O := X.presheaf) f.val
  exact LinearMap.surjective_of_ne_zero (f := g) fun h ↦ ha <|
    stalk_injective_of_mono f x ((LinearMap.congr_fun h a).trans (map_zero _).symm)

/-- Let `G` be a coherent module whose stalk at the image of the generic point of an integral closed
subscheme `Z` is annihilated by the maximal ideal and of length one.  Then the direct image of a
nonzero coherent ideal of `Z` is a submodule of `G` with the same stalk at this point. -/
private theorem exists_ideal_pushforward_mono_stalk_surjective {X Z : Scheme.{u}} [IsNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z] (G : X.Modules) [G.IsCoherent]
    (hGη : i (genericPoint Z) ∈ SheafOfModules.supp G)
    (hGann : DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G (i (genericPoint Z)))
    (hGlen :
      letI : Module (X.presheaf.stalk (i (genericPoint Z)))
          (G.presheaf.stalk (i (genericPoint Z))) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) G.val (i (genericPoint Z))
      Module.length (X.presheaf.stalk (i (genericPoint Z)))
        (G.presheaf.stalk (i (genericPoint Z))) = 1) :
    ∃ (A : (SheafOfModules.unit Z.ringCatSheaf).Submodule) (_ : A.toSheafOfModules.IsCoherent)
      (f : (Scheme.Modules.pushforward i).obj A.toSheafOfModules ⟶ G),
      ¬ IsZero A.toSheafOfModules ∧ Mono f ∧
        Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab (i (genericPoint Z))).map
          (Scheme.Modules.Hom.mapPresheaf f)).hom) := by
  let L := Scheme.Modules.pushforward i
  obtain ⟨r, A, hAc, -, ψ, hψ, U, hU, hψU⟩ :=
    DCAG.ClosedImmersion.exists_idealCoproduct_pushforward_mono_isIso_near_genericPoint
      i (genericPoint Z) (genericPoint_spec Z) G hGann
  have hψst := isIso_stalk_of_isIso_restrict ψ U (i (genericPoint Z)) hU
  have hne : ¬ IsZero (∐ fun _ : Fin r => (A.toSheafOfModules : Z.Modules)) := fun h => by
    have hMξ := mem_supp_of_stalk_surjective ψ _
      ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance) hGη
    rw [_root_.SheafOfModules.supp_eq_empty_of_isZero (L.map_isZero h)] at hMξ
    exact hMξ
  have hA₀ : ¬ IsZero A.toSheafOfModules := fun hz => hne (isZero_coproduct _ fun _ => hz)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (fun h => hne (isZero_coproduct _ fun j => Fin.elim0 (h ▸ j)) : r ≠ 0)
  have : HasFiniteBiproducts Z.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  let ι := Limits.Sigma.ι (fun _ : Fin (n + 1) => (A.toSheafOfModules : Z.Modules)) (Fin.last n)
  have hι : Mono ι := by dsimp only [ι]; infer_instance
  let f : L.obj A.toSheafOfModules ⟶ G := L.map ι ≫ ψ
  have hf : Mono f := by dsimp only [f]; infer_instance
  refine ⟨A, hAc, f, hA₀, hf, stalk_surjective_of_length_eq_one f _ hGlen ?_⟩
  refine (mem_supp_pushforward_iff i A.toSheafOfModules (genericPoint Z)).mpr ?_
  rw [supp_ideal_eq_univ A hAc hA₀]
  trivial

/-- Let `P` hold for the coherent modules with support in `T` whose support does not contain `ξ`,
and for every term of a short exact sequence if it holds for the two others.  Then `P` holds for a
coherent submodule of `G` with the same stalk at `ξ` if and only if it holds for `G`. -/
private theorem property_iff_of_mono {X : Scheme.{u}} (P : X.Modules → Prop) (T : Set X) (ξ : X)
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      ((P S.X₁ ∧ P S.X₂ → P S.X₃) ∧
        (P S.X₁ ∧ P S.X₃ → P S.X₂) ∧
        (P S.X₂ ∧ P S.X₃ → P S.X₁)))
    (hsmall : ∀ Q : X.Modules, Q.IsCoherent →
      SheafOfModules.supp Q ⊆ T → ξ ∉ SheafOfModules.supp Q → P Q)
    {F G : X.Modules} (g : F ⟶ G) [Mono g] (hF : F.IsCoherent) (hG : G.IsCoherent)
    (hGT : SheafOfModules.supp G ⊆ T)
    (hg : Function.Surjective (((TopCat.Presheaf.stalkFunctor Ab ξ).map
      (Scheme.Modules.Hom.mapPresheaf g)).hom)) : P F ↔ P G := by
  have hQc := DCAG.SheafOfModules.isCoherent_cokernel g
  have hQP := hsmall (cokernel g) hQc ((supp_subset_of_epi (cokernel.π g)).trans hGT)
    (notMem_supp_cokernel_of_stalk_surjective g ξ hg)
  have h := hexact (ShortComplex.mk g (cokernel.π g) (cokernel.condition g))
    (ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact g) inferInstance
      inferInstance) hF hG hQc
  exact ⟨fun hp => h.2.1 ⟨hp, hQP⟩, fun hp => h.2.2 ⟨hp, hQP⟩⟩

/-- **Stacks 01YH.** Let `X` be a Noetherian scheme, `Z₀` an irreducible closed subset with generic
point `ξ`, and `P` a property of the coherent modules on `X` which holds for every term of a short
exact sequence if it holds for the two others.  Suppose that `P` holds for the direct images of the
quasi-coherent ideals of the integral closed subschemes strictly contained in `Z₀`, and for a
coherent module with support `Z₀` whose stalk at `ξ` is annihilated by the maximal ideal and of
length one.  Then `P` holds for the coherent modules with support in `Z₀`. -/
@[stacks 01YH]
public theorem property_of_irreducible_support
    (X : Scheme.{u}) [IsNoetherian X]
    (Z₀ : Set X) (hZ₀ : IsClosed Z₀)
    (ξ : X) (hξ : IsGenericPoint ξ Z₀)
    (P : X.Modules → Prop)
    (hexact : ∀ (S : ShortComplex X.Modules), S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      ((P S.X₁ ∧ P S.X₂ → P S.X₃) ∧
        (P S.X₁ ∧ P S.X₃ → P S.X₂) ∧
        (P S.X₂ ∧ P S.X₃ → P S.X₁)))
    (hproper : ∀ (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i]
      [IsIntegral Z], Set.range i.base ⊂ Z₀ →
      ∀ (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
        [I.toSheafOfModules.IsQuasicoherent],
        P ((Scheme.Modules.pushforward i).obj I.toSheafOfModules))
    (hgeneric : ∃ G : X.Modules,
      G.IsCoherent ∧ SheafOfModules.supp G = Z₀ ∧
      DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G ξ ∧
      (letI : Module (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) G.val ξ
       Module.length (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) = 1) ∧
      P G) :
    ∀ F : X.Modules, F.IsCoherent → SheafOfModules.supp F ⊆ Z₀ → P F := by
  obtain ⟨G, hGc, hGs, hGann, hGlen, hGP⟩ := hgeneric
  have hzero := property_terminal_of_property X P hexact hGc hGP
  have hext (S : ShortComplex X.Modules) (hS : S.ShortExact) h1 h2 h3 h h' : P S.X₂ :=
    (hexact S hS h1 h2 h3).2.1 ⟨h, h'⟩
  have hsmall (Q : X.Modules) (hQ : Q.IsCoherent) (hQT : SheafOfModules.supp Q ⊆ Z₀)
      (hQξ : ξ ∉ SheafOfModules.supp Q) : P Q :=
    property_of_supp_subset P hzero hext (SheafOfModules.supp Q)
      (fun {Z} i _ _ hi H _ _ => hproper Z i
        (hi.trans_ssubset (supp_ssubset_of_genericPoint_notMem Q hξ hQT hQξ)) H) Q hQ le_rfl
  refine property_of_supp_subset P hzero hext Z₀ fun {Z} i _ _ hi H _ hH₀ => ?_
  obtain heq | hlt := hi.eq_or_ssubset
  · have hgen := (genericPoint_spec Z).image i.continuous
    rw [Set.image_univ, heq, hZ₀.closure_eq] at hgen
    obtain rfl : i (genericPoint Z) = ξ := hgen.eq hξ
    obtain ⟨A, hAc, f, hA₀, hf, hfst⟩ := exists_ideal_pushforward_mono_stalk_surjective i G
      (hGs ▸ hξ.mem) hGann hGlen
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
    obtain ⟨B, hBc, a, b, ha, hb, haξ, hbξ⟩ :=
      exists_ideal_mono_isIso_stalk A H hAc (isCoherent_ideal i H) hA₀ hH₀
    have hsupp (F : Z.Modules) := (supp_pushforward_subset_range i F).trans hi
    have hiff {K L : X.Modules} (g : K ⟶ L) [Mono g] := property_iff_of_mono P Z₀ _ hexact hsmall g
    have hL := FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite i
    have := isIso_stalk_pushforward_map i a (genericPoint Z)
    have := isIso_stalk_pushforward_map i b (genericPoint Z)
    have hPB := (hiff ((Scheme.Modules.pushforward i).map a) (hL _) (hL _) (hsupp _)
      ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance)).2
        ((hiff f (hL _) hGc hGs.subset hfst).2 hGP)
    exact (hiff ((Scheme.Modules.pushforward i).map b) (hL _) (isCoherent_pushforward_ideal i H)
      (hsupp _) ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance)).1 hPB
  · exact hproper Z i hlt H

end DCAG.AlgebraicGeometry.IrreducibleSupportDevissage

end
