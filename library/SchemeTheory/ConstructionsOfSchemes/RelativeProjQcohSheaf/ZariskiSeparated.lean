/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ZariskiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentAlgebraCongr
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.MorphismDescentAgree
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Strict equivalence of quadruples is local

Let `𝒜` be a graded algebra on a scheme `S`. Two quadruples over `T ⟶ S` are strictly equivalent if
their restrictions to the members of an open cover of `T` are. Hence an element of `F_d(T)` is
determined by its restrictions to an open cover: the functor `F_d` is a separated presheaf.

The proof does not glue the isomorphisms of the invertible sheaves. The components of degree one of
the two maps `ψ` are epimorphisms from `f^*𝒜_d`, and each kills the kernel of the other, since it
does so locally. This gives an isomorphism of the invertible sheaves.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_of_cover`: strict
  equivalence is local on `T`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.eq_of_pullback_eq_of_cover`: an element of
  `F_d(T)` is determined by its restrictions to an open cover.

## References

* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory modulesAbelian

variable {T' T S : Scheme.{u}}

/-! ### Two epimorphisms whose kernels kill each other -/

/-- Let `p : X ⟶ Y` and `q : X ⟶ Z` be epimorphisms in an abelian category, each of which kills the
kernel of the other. Then there is an isomorphism `e : Y ≅ Z` with `p ≫ e = q`. -/
private theorem exists_iso_of_epi_pair {C : Type*} [Category C] [Abelian C] {X Y Z : C}
    (p : X ⟶ Y) (q : X ⟶ Z) [Epi p] [Epi q]
    (hpq : kernel.ι p ≫ q = 0) (hqp : kernel.ι q ≫ p = 0) :
    ∃ e : Y ≅ Z, p ≫ e.hom = q :=
  ⟨{ hom := Abelian.epiDesc p q hpq
     inv := Abelian.epiDesc q p hqp
     hom_inv_id := by
       rw [← cancel_epi p, Category.comp_id, ← Category.assoc, Abelian.comp_epiDesc,
         Abelian.comp_epiDesc]
     inv_hom_id := by
       rw [← cancel_epi q, Category.comp_id, ← Category.assoc, Abelian.comp_epiDesc,
         Abelian.comp_epiDesc] },
    Abelian.comp_epiDesc p q hpq⟩

/-! ### Locality of morphisms of sheaves of modules -/

/-- Two morphisms of sheaves of modules are equal if their inverse images on the members of an open
cover are. -/
theorem hom_ext_of_opens_cover
    {M N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)} {φ φ' : M ⟶ N}
    {ι : Type*} (W : ι → T.Opens) (hW : ∀ x : T, ∃ a, x ∈ W a)
    (h : ∀ a, (pullbackFunctor (ringedSpaceHom (W a).ι)).map φ =
      (pullbackFunctor (ringedSpaceHom (W a).ι)).map φ') : φ = φ' :=
  DCAG.AlgebraicGeometry.ModuleLimits.hom_ext_of_pullback_cover W hW h

/-- The inverse image of the zero morphism is zero. -/
private theorem map_zero_pullbackFunctor (g : T' ⟶ T)
    (M N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) :
    (pullbackFunctor (ringedSpaceHom g)).map (0 : M ⟶ N) = 0 :=
  (Scheme.Modules.pullback g).map_zero M N

/-- If the inverse image of `q` factors through that of `p` on each member of an open cover, then
`q` kills the kernel of `p`. -/
private theorem kernel_comp_eq_zero_of_cover {ι : Type*} (W : ι → T.Opens)
    (hW : ∀ x : T, ∃ a, x ∈ W a)
    {M N N' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)} (p : M ⟶ N) (q : M ⟶ N')
    (h : ∀ a, ∃ v, (pullbackFunctor (ringedSpaceHom (W a).ι)).map p ≫ v =
      (pullbackFunctor (ringedSpaceHom (W a).ι)).map q) :
    kernel.ι p ≫ q = 0 := by
  refine hom_ext_of_opens_cover W hW fun a ↦ ?_
  obtain ⟨v, hv⟩ := h a
  rw [CategoryTheory.Functor.map_comp, ← hv, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, kernel.condition, map_zero_pullbackFunctor, zero_comp,
    map_zero_pullbackFunctor]

/-! ### Homomorphisms with isomorphic inverse images -/

namespace Twisting

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-- If `w` carries the pullback of `ψ` to the pullback of `ψ'` in degree `n`, then `w`, up to the
comparison of the tensor powers with inverse images, carries the inverse image of `ψ_n` to that of
`ψ'_n`. -/
theorem map_app_comp_of_pullbackApp (ψ : Twisting f A d L) (ψ' : Twisting f A d L')
    (g : T' ⟶ T) (n : ℤ)
    (w : (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L)).piece n ⟶
      (laurent ((pullbackFunctor (ringedSpaceHom g)).obj L')).piece n)
    (h : ψ.pullbackApp g n ≫ w = ψ'.pullbackApp g n) :
    (pullbackFunctor (ringedSpaceHom g)).map (ψ.app n) ≫
        laurentPullback g L n ≫ w ≫ inv (laurentPullback g L' n) =
      (pullbackFunctor (ringedSpaceHom g)).map (ψ'.app n) := by
  have h2 : (pullbackFunctor (ringedSpaceHom g)).map (ψ.app n) ≫ laurentPullback g L n ≫ w =
      (pullbackFunctor (ringedSpaceHom g)).map (ψ'.app n) ≫ laurentPullback g L' n :=
    (cancel_epi (compComparison g f (A.piece (n * d)))).mp
      (by simpa only [Twisting.pullbackApp, Category.assoc] using h)
  have hassoc : (pullbackFunctor (ringedSpaceHom g)).map (ψ.app n) ≫
        laurentPullback g L n ≫ w ≫ inv (laurentPullback g L' n) =
      ((pullbackFunctor (ringedSpaceHom g)).map (ψ.app n) ≫ laurentPullback g L n ≫ w) ≫
        inv (laurentPullback g L' n) := by
    simp only [Category.assoc]
  rw [hassoc, h2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- If the morphism on the pullbacks given by `u` carries the pullback of `ψ` to the pullback of
`ψ'` in degree `n`, then the inverse images of `ψ_n ≫ u` and `ψ'_n` are equal. -/
theorem map_app_comp_of_pullbackApp_laurentTransport (ψ : Twisting f A d L)
    (ψ' : Twisting f A d L') (g : T' ⟶ T) (n : ℤ)
    (u : (laurent L).piece n ⟶ (laurent L').piece n)
    (h : ψ.pullbackApp g n ≫ laurentTransport g L L' n n u = ψ'.pullbackApp g n) :
    (pullbackFunctor (ringedSpaceHom g)).map (ψ.app n ≫ u) =
      (pullbackFunctor (ringedSpaceHom g)).map (ψ'.app n) := by
  have hu : laurentPullback g L n ≫ laurentTransport g L L' n n u ≫
      inv (laurentPullback g L' n) = (pullbackFunctor (ringedSpaceHom g)).map u := by
    simp only [laurentTransport, Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [CategoryTheory.Functor.map_comp, ← hu]
  exact ψ.map_app_comp_of_pullbackApp ψ' g n _ h

/-- A morphism `u` carries `ψ_n` to `ψ'_n` if it does so on each member of an open cover. -/
theorem app_comp_eq_of_cover {ι : Type*} (W : ι → T.Opens) (hW : ∀ x : T, ∃ a, x ∈ W a)
    (ψ : Twisting f A d L) (ψ' : Twisting f A d L') (n : ℤ)
    (u : (laurent L).piece n ⟶ (laurent L').piece n)
    (h : ∀ a, ψ.pullbackApp (W a).ι n ≫ laurentTransport (W a).ι L L' n n u =
      ψ'.pullbackApp (W a).ι n) :
    ψ.app n ≫ u = ψ'.app n :=
  hom_ext_of_opens_cover W hW fun a ↦
    ψ.map_app_comp_of_pullbackApp_laurentTransport ψ' (W a).ι n u (h a)

end Twisting

/-! ### Strict equivalence of quadruples is local -/

namespace Quadruple

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- An isomorphism of the algebras of tensor powers given by `β` in degree one is `β` under the
identification of `L^{⊗1}` with `L`. -/
private theorem app_one_comp_oneIsoL {P Q : Quadruple f A d} {β : P.L ≅ Q.L}
    {γ : laurent P.L ≅ laurent Q.L} (h1 : γ.hom.app 1 = (pieceOneIso β).hom) :
    γ.hom.app 1 ≫ (oneIsoL Q.L).hom = (oneIsoL P.L).hom ≫ β.hom := by
  have h : γ.hom.app 1 = P.oneIso.hom ≫ β.hom ≫ Q.oneIso.inv := h1
  rw [h]
  simp

/-- If two quadruples are strictly equivalent on each member of an open cover, then there is an
isomorphism of the first tensor powers of their invertible sheaves that carries `ψ₁` to `ψ'₁`. -/
private theorem exists_iso_app_one_of_cover {ι : Type*} (W : ι → T.Opens)
    (hW : ∀ x : T, ∃ a, x ∈ W a) (P Q : Quadruple f A d)
    (h : ∀ a, StrictlyEquivalent (P.pullback (W a).ι) (Q.pullback (W a).ι)) :
    ∃ e : (laurent P.L).piece 1 ≅ (laurent Q.L).piece 1,
      P.twisting.app 1 ≫ e.hom = Q.twisting.app 1 := by
  let := P.epi_app_one
  let := Q.epi_app_one
  refine exists_iso_of_epi_pair _ _ (kernel_comp_eq_zero_of_cover W hW _ _ fun a ↦ ?_)
    (kernel_comp_eq_zero_of_cover W hW _ _ fun a ↦ ?_)
  · obtain ⟨β, γ, -, hψ⟩ := h a
    exact ⟨_, P.twisting.map_app_comp_of_pullbackApp Q.twisting (W a).ι 1 (γ.hom.app 1) (hψ 1)⟩
  · obtain ⟨β, γ, -, hψ⟩ := h a
    have hγ : γ.hom.app 1 ≫ γ.inv.app 1 =
        CategoryStruct.id ((laurent (P.pullback (W a).ι).L).piece 1) :=
      congrArg (fun φ : laurent (P.pullback (W a).ι).L ⟶ laurent (P.pullback (W a).ι).L ↦
        φ.app 1) γ.hom_inv_id
    refine ⟨_, Q.twisting.map_app_comp_of_pullbackApp P.twisting (W a).ι 1 (γ.inv.app 1) ?_⟩
    change (Q.pullback (W a).ι).twisting.app 1 ≫ γ.inv.app 1 =
      (P.pullback (W a).ι).twisting.app 1
    rw [← hψ 1, Category.assoc, hγ, Category.comp_id]

/-- Let `Γ` be an isomorphism of the algebras of tensor powers that carries `ψ₁` to `ψ'₁`, and let
`β` and `γ` give a strict equivalence of the pullbacks of the quadruples along `g`. Then the
pullback of `Γ` is `γ` in every degree. -/
private theorem laurentTransport_app_eq (P Q : Quadruple f A d) (g : T' ⟶ T)
    (Γ : laurent P.L ≅ laurent Q.L) (hΓ : P.twisting.app 1 ≫ Γ.hom.app 1 = Q.twisting.app 1)
    (β : (P.pullback g).L ≅ (Q.pullback g).L)
    (γ : laurent (P.pullback g).L ≅ laurent (Q.pullback g).L)
    (h1 : γ.hom.app 1 = (pieceOneIso β).hom)
    (hψ : (P.pullback g).twisting.app 1 ≫ γ.hom.app 1 = (Q.pullback g).twisting.app 1)
    (n : ℤ) : laurentTransport g P.L Q.L n n (Γ.hom.app n) = γ.hom.app n := by
  let : Epi ((P.pullback g).twisting.app 1) := (P.pullback g).epi_app_one
  have hδ1 : (P.pullback g).twisting.app 1 ≫ laurentTransport g P.L Q.L 1 1 (Γ.hom.app 1) =
      (Q.pullback g).twisting.app 1 :=
    Twisting.pullbackApp_comp_laurentTransport_of_app P.twisting Q.twisting g 1
      (Γ.hom.app 1) hΓ
  have heq1 : laurentTransport g P.L Q.L 1 1 (Γ.hom.app 1) = γ.hom.app 1 :=
    (cancel_epi ((P.pullback g).twisting.app 1)).mp (hδ1.trans hψ.symm)
  have hone : γ.hom.app 1 ≫ (oneIsoL (Q.pullback g).L).hom =
      (oneIsoL (P.pullback g).L).hom ≫ β.hom := app_one_comp_oneIsoL h1
  exact laurent_app_eq_of_app_one (γ := laurentPullbackHom g Γ.hom)
    (γ' := γ.hom) (e := β) (by rw [laurentPullbackHom_app, heq1]; exact hone) hone n

/-- Two quadruples over `f : T ⟶ S` are strictly equivalent if their restrictions to the members of
an open cover of `T` are. -/
theorem strictlyEquivalent_of_cover {ι : Type*} (W : ι → T.Opens)
    (hW : ∀ x : T, ∃ a, x ∈ W a) (P Q : Quadruple f A d)
    (h : ∀ a, StrictlyEquivalent (P.pullback (W a).ι) (Q.pullback (W a).ι)) :
    StrictlyEquivalent P Q := by
  obtain ⟨e, he⟩ := exists_iso_app_one_of_cover W hW P Q h
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : laurent P.L ≅ laurent Q.L, Γ.hom.app 1 = e.hom :=
    ⟨laurentCongrIso ((oneIsoL P.L).symm ≪≫ e ≪≫ oneIsoL Q.L), by
      rw [laurentCongrIso_app_one]; simp⟩
  refine (strictlyEquivalent_iff_exists_hom P Q).mpr ⟨Γ, fun n ↦ ?_⟩
  refine Twisting.app_comp_eq_of_cover W hW P.twisting Q.twisting n (Γ.hom.app n) fun a ↦ ?_
  obtain ⟨β, γ, h1, hψ⟩ := h a
  rw [laurentTransport_app_eq P Q (W a).ι Γ (by rw [hΓ]; exact he) β γ h1 (hψ 1) n]
  exact hψ n

end Quadruple

/-! ### `F_d` is a separated presheaf -/

/-- An element of `F_d(T)` is determined by its restrictions to the members of an open cover of
`T`. -/
theorem Fd.eq_of_pullback_eq_of_cover
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    {ι : Type*} (W : ι → T.Opens) (hW : ∀ x : T, ∃ a, x ∈ W a) (ξ η : Fd A d T)
    (h : ∀ a, Fd.pullback (W a).ι ξ = Fd.pullback (W a).ι η) : ξ = η := by
  obtain ⟨f₁, q₁⟩ := ξ
  obtain ⟨f₂, q₂⟩ := η
  obtain rfl : f₁ = f₂ := by
    refine Scheme.hom_ext_of_forall f₁ f₂ fun x ↦ ?_
    obtain ⟨a, ha⟩ := hW x
    exact ⟨W a, ha, congrArg (fun ζ : Fd A d (W a) ↦ ζ.1) (h a)⟩
  obtain ⟨P, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨Q, rfl⟩ := Quotient.exists_rep q₂
  refine (Fd.mk_eq_mk_iff P Q).mpr (Quadruple.strictlyEquivalent_of_cover W hW P Q fun a ↦ ?_)
  exact (Fd.mk_eq_mk_iff (P.pullback (W a).ι) (Q.pullback (W a).ι)).mp (h a)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
