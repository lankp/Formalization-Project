/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/SectionUniverseLiftDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# Quasi-coherence and the universe of the sections

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- Let `L` be full and let `b` be a coproduct of morphisms `U ≅ L(V) ⟶ L(Z)`. Then `b`
factors through `L` of the coproduct of the morphisms `V ⟶ Z` that occur, by a split epimorphism. -/
private theorem exists_comp_map_sigmaDesc_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (L : 𝒞 ⥤ 𝒟)
    [L.Full] {V Z : 𝒞} {U P : 𝒟} (γ : L.obj V ≅ U) {I : Type*} {ι : I → (U ⟶ P)}
    (hP : IsColimit (Cofan.mk P ι)) (b : P ⟶ L.obj Z) {A : Set (V ⟶ Z)}
    (hA : A = Set.range fun i ↦ L.preimage (γ.hom ≫ ι i ≫ b)) [HasCoproduct fun _ : A ↦ V]
    [PreservesColimit (Discrete.functor fun _ : A ↦ V) L] :
    ∃ (d : P ⟶ L.obj (∐ fun _ : A ↦ V)) (j : L.obj (∐ fun _ : A ↦ V) ⟶ P),
      d ≫ L.map (Sigma.desc fun s : A ↦ s.1) = b ∧ j ≫ d = 𝟙 _ := by
  subst hA
  set A := Set.range fun i ↦ L.preimage (γ.hom ≫ ι i ≫ b)
  let c (i : I) : A := ⟨L.preimage (γ.hom ≫ ι i ≫ b), i, rfl⟩
  have hc (s : A) : c s.2.choose = s := Subtype.ext s.2.choose_spec
  have hL : IsColimit (Cofan.mk (L.obj (∐ fun _ : A ↦ V))
      (fun s ↦ γ.inv ≫ L.map (Sigma.ι (fun _ : A ↦ V) s))) :=
    isColimitCofanCompIso γ.symm _
      (isColimitCofanMkObjOfIsColimit L _ _ (coproductIsCoproduct fun _ : A ↦ V))
  let d := Cofan.IsColimit.desc hP fun i ↦ γ.inv ≫ L.map (Sigma.ι (fun _ : A ↦ V) (c i))
  have hd (i) : ι i ≫ d = γ.inv ≫ L.map (Sigma.ι (fun _ : A ↦ V) (c i)) :=
    Cofan.IsColimit.fac hP _ i
  refine ⟨d, Cofan.IsColimit.desc hL fun s ↦ ι s.2.choose, ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext hP _ _ fun i ↦ ?_
    rw [Limits.cofan_mk_inj, ← Category.assoc, hd i, Category.assoc, ← L.map_comp,
      Sigma.ι_comp_desc, L.map_preimage, Iso.inv_hom_id_assoc]
  · refine Cofan.IsColimit.hom_ext hL _ _ fun s ↦ ?_
    rw [← Category.assoc, Cofan.IsColimit.fac hL, hd, hc]
    exact (Category.comp_id _).symm

/-- A fully faithful functor `L` reflects a cokernel `Z` of `α`, if `L(α)` and `L(Z)` are compared
with a morphism `a` and its cokernel by a split epimorphism. -/
private theorem nonempty_isColimit_cokernelCofork_of_fullyFaithful {𝒞 𝒟 : Type*} [Category 𝒞]
    [Category 𝒟] [HasZeroMorphisms 𝒞] [HasZeroMorphisms 𝒟] (L : 𝒞 ⥤ 𝒟) [L.Full] [L.Faithful]
    [L.PreservesZeroMorphisms] {X Y Z : 𝒞} {α : Y ⟶ X} {π : X ⟶ Z} (hαπ : α ≫ π = 0) {P Q : 𝒟}
    {a : Q ⟶ P} {b : P ⟶ L.obj Z} {hab : a ≫ b = 0} (hb : IsColimit (CokernelCofork.ofπ b hab))
    {d : P ⟶ L.obj X} {j : L.obj X ⟶ P} (hdb : d ≫ L.map π = b) (hjd : j ≫ d = 𝟙 _)
    {ε : Q ⟶ L.obj Y} (hεα : ε ≫ L.map α = a ≫ d) :
    Nonempty (IsColimit (CokernelCofork.ofπ π hαπ)) := by
  have hLπepi : Epi (L.map π) := by
    have : Epi (d ≫ L.map π) := by rw [hdb]; exact Cofork.IsColimit.epi hb
    exact epi_of_epi d _
  have hπepi : Epi π := ⟨fun {_} p q hpq ↦ L.map_injective
    ((cancel_epi (L.map π)).mp (by rw [← L.map_comp, ← L.map_comp, hpq]))⟩
  refine ⟨CokernelCofork.IsColimit.ofπ' _ _ fun {T} k hk ↦ ?_⟩
  have h0 : a ≫ d ≫ L.map k = 0 := by
    rw [← Category.assoc, ← hεα, Category.assoc, ← L.map_comp, hk, L.map_zero, comp_zero]
  obtain ⟨n, hn⟩ := CokernelCofork.IsColimit.desc' hb (d ≫ L.map k) h0
  have hn' : b ≫ n = d ≫ L.map k := hn
  refine ⟨L.preimage n, L.map_injective ?_⟩
  rw [L.map_comp, L.map_preimage, ← Category.id_comp (L.map π ≫ n), ← hjd, Category.assoc,
    ← Category.assoc d, hdb, hn', ← Category.assoc, hjd, Category.id_comp]

open Classical in
private theorem HasGlobalPresentation.of_uliftForPresentation'_aux1 {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat} {M : SheafOfModules.{m} R}
    {I K : Type (max u v r m t)} {P Q : SheafOfModules R}
    {ι : I → ((unit R).uliftForPresentation ⟶ P)} {κ : K → ((unit R).uliftForPresentation ⟶ Q)}
    {a : Q ⟶ P} {b : P ⟶ M.uliftForPresentation.uliftForPresentation}
    [HasSheafify J AddCommGrpCat.{max u v r m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r m}] :
    let L := uliftForPresentationFunctor.{u, v, r, max u v r m, t} (R := R)
    let unitV := uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R)
    let MV := uliftForPresentation.{u, v, r, m, max u v r} M
    let γ : L.obj unitV ≅ uliftForPresentation.{u, v, r, r, max u v t m} (SheafOfModules.unit R) :=
      uliftForPresentationCompIso.{u, v, r, r, max u v m, t} (SheafOfModules.unit R)
    let δ : L.obj MV ≅ uliftForPresentation.{u, v, r, max t m, max u v r}
        (uliftForPresentation.{u, v, r, m, t} M) :=
      uliftForPresentationCompIso.{u, v, r, m, max u v r, t} M ≪≫
        (uliftForPresentationCompIso.{u, v, r, m, t, max u v r} M).symm
    a ≫ b ≫ δ.inv = 0 →
    ∀ (d : P ⟶
      L.obj
        (∐ fun (_x : ↑(Set.range fun (i : I) ↦ L.preimage (γ.hom ≫ ι i ≫ b ≫ δ.inv))) ↦ unitV)),
    let π := Sigma.desc fun s : Set.range fun i ↦ L.preimage (γ.hom ≫ ι i ≫ b ≫ δ.inv) ↦ s.1
    d ≫ L.map π = b ≫ δ.inv →
    let α := Sigma.desc fun s : Set.range fun k ↦ L.preimage (γ.hom ≫ κ k ≫ a ≫ d) ↦ s.1
    α ≫ π = 0 := by
  intro L unitV MV γ δ hab₀ d π hdb α
  classical
  refine Sigma.hom_ext _ _ fun s ↦ ?_
  obtain ⟨k, hk⟩ := s.2
  rw [← Category.assoc, Sigma.ι_comp_desc, comp_zero, ← hk]
  refine L.map_injective ?_
  rw [L.map_comp, L.map_preimage, L.map_zero, Category.assoc, Category.assoc, Category.assoc,
    hdb, hab₀, comp_zero, comp_zero]

open Classical in
private theorem HasGlobalPresentation.of_uliftForPresentation'_aux2 {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat} {M : SheafOfModules.{m} R}
    {I K : Type (max u v r m t)} {P Q : SheafOfModules R}
    {ι : I → ((unit R).uliftForPresentation ⟶ P)} {κ : K → ((unit R).uliftForPresentation ⟶ Q)}
    {a : Q ⟶ P} {b : P ⟶ M.uliftForPresentation.uliftForPresentation}
    [HasSheafify J AddCommGrpCat.{max u v r m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r m}] :
    let L := uliftForPresentationFunctor.{u, v, r, max u v r m, t} (R := R)
    let unitV := uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R)
    let MV := uliftForPresentation.{u, v, r, m, max u v r} M
    let γ : L.obj unitV ≅ uliftForPresentation.{u, v, r, r, max u v t m} (SheafOfModules.unit R) :=
      uliftForPresentationCompIso.{u, v, r, r, max u v m, t} (SheafOfModules.unit R)
    let δ : L.obj MV ≅ uliftForPresentation.{u, v, r, max t m, max u v r}
        (uliftForPresentation.{u, v, r, m, t} M) :=
      uliftForPresentationCompIso.{u, v, r, m, max u v r, t} M ≪≫
        (uliftForPresentationCompIso.{u, v, r, m, t, max u v r} M).symm
    ∀ (hab₀ : a ≫ b ≫ δ.inv = 0) (_hb₀ : IsColimit (CokernelCofork.ofπ (b ≫ δ.inv) hab₀)) (d : P ⟶
      L.obj
        (∐ fun (_x : ↑(Set.range fun (i : I) ↦ L.preimage (γ.hom ≫ ι i ≫ b ≫ δ.inv))) ↦ unitV))
      (j : L.obj
        (∐ fun (_x : ↑(Set.range fun (i : I) ↦ L.preimage (γ.hom ≫ ι i ≫ b ≫ δ.inv))) ↦ unitV) ⟶
      P),
    (j ≫ d =
      𝟙
      (L.obj
      (∐ fun (_x : ↑(Set.range fun (i : I) ↦ L.preimage (γ.hom ≫ ι i ≫ b ≫ δ.inv))) ↦ unitV))) →
    let π := Sigma.desc fun s : Set.range fun i ↦ L.preimage (γ.hom ≫ ι i ≫ b ≫ δ.inv) ↦ s.1
    d ≫ L.map π = b ≫ δ.inv →
    ∀
      (ε : Q ⟶ L.obj (∐ fun (_x : ↑(Set.range fun (i : K) ↦
        L.preimage (γ.hom ≫ κ i ≫ a ≫ d))) ↦ unitV)),
    (ε ≫
      L.map
      (Sigma.desc fun (s : ↑(Set.range fun (i : K) ↦ L.preimage (γ.hom ≫ κ i ≫ a ≫ d))) ↦
      ↑s) =
      a ≫ d) → M.HasGlobalPresentation := by
  intro L unitV MV γ δ hab₀ hb₀ d j hjd π hdb ε hεα
  classical
  set α := Sigma.desc fun s : Set.range fun k ↦ L.preimage (γ.hom ≫ κ k ≫ a ≫ d) ↦ s.1
  have hαπ : α ≫ π = 0 := HasGlobalPresentation.of_uliftForPresentation'_aux1 hab₀ d hdb
  exact ⟨_, _, _, _, _, _, ⟨coproductIsCoproduct _⟩, ⟨coproductIsCoproduct _⟩, α, π, hαπ,
    nonempty_isColimit_cokernelCofork_of_fullyFaithful L hαπ hb₀ hdb hjd hεα⟩

/-- If the lift of `M` to a larger universe has a global presentation, then so does `M`. -/
theorem HasGlobalPresentation.of_uliftForPresentation' {M : SheafOfModules.{m} R}
    (h : (uliftForPresentation.{u, v, r, m, t} M).HasGlobalPresentation) :
    M.HasGlobalPresentation := by
  classical
  obtain ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨hb⟩⟩ := h
  have hs₁ : HasSheafify J AddCommGrpCat.{max u v r m} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v r m, v, u} J
  have hw₁ : J.WEqualsLocallyBijective AddCommGrpCat.{max u v r m} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v r m, u, v} J
  have hs₂ : HasSheafify J AddCommGrpCat.{max u v r t m} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v r t m, v, u} J
  have hw₂ : J.WEqualsLocallyBijective AddCommGrpCat.{max u v r t m} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v r t m, u, v} J
  have hpc : PreservesColimitsOfSize.{max u v r m, max u v r m}
      (uliftForPresentationFunctor.{u, v, r, max u v r m, t} (R := R)) :=
    preservesColimitsOfSize_uliftForPresentationFunctor.{u, v, r, max u v m, t}
  set L := uliftForPresentationFunctor.{u, v, r, max u v r m, t} (R := R) with hL
  set unitV := uliftForPresentation.{u, v, r, r, max u v m} (SheafOfModules.unit R) with hunitV
  set MV := uliftForPresentation.{u, v, r, m, max u v r} M with hMV
  let γ : L.obj unitV ≅ uliftForPresentation.{u, v, r, r, max u v t m} (SheafOfModules.unit R) :=
    uliftForPresentationCompIso.{u, v, r, r, max u v m, t} (SheafOfModules.unit R)
  let δ : L.obj MV ≅ uliftForPresentation.{u, v, r, max t m, max u v r}
      (uliftForPresentation.{u, v, r, m, t} M) :=
    uliftForPresentationCompIso.{u, v, r, m, max u v r, t} M ≪≫
      (uliftForPresentationCompIso.{u, v, r, m, t, max u v r} M).symm
  have hab₀ : a ≫ b ≫ δ.inv = 0 := by rw [← Category.assoc, hab, zero_comp]
  have hb₀ : IsColimit (CokernelCofork.ofπ (b ≫ δ.inv) hab₀) :=
    hb.ofIsoColimit (Cofork.ext δ.symm rfl)
  obtain ⟨d, j, hdb, hjd⟩ := exists_comp_map_sigmaDesc_eq L γ hP (b ≫ δ.inv) rfl
  set π := Sigma.desc fun s : Set.range fun i ↦ L.preimage (γ.hom ≫ ι i ≫ b ≫ δ.inv) ↦ s.1
  obtain ⟨ε, _, hεα, _⟩ := exists_comp_map_sigmaDesc_eq L γ hQ (a ≫ d) rfl
  exact HasGlobalPresentation.of_uliftForPresentation'_aux2 hab₀ hb₀ d j hjd hdb ε hεα

/-- If the lift of `M` to a larger universe is quasi-coherent, then so is `M`. -/
theorem IsQuasicoherentOnSite.of_uliftForPresentation' {M : SheafOfModules.{m} R}
    (h : (uliftForPresentation.{u, v, r, m, t} M).IsQuasicoherentOnSite) :
    M.IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U := by
    obtain ⟨I, V, f, hcover, hpres⟩ := h.locally_hasGlobalPresentation U
    exact ⟨I, V, f, hcover, fun i ↦
      HasGlobalPresentation.of_uliftForPresentation'.{max u v, v, r, m, t} (hpres i)⟩

end SheafOfModules
