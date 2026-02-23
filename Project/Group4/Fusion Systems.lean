/-张杰涵：做了2.6的一部分-/

import Mathlib

universe u v

namespace FusionSystems

def conjugation {G : Type*} [Group G] (g : G) : G ≃* G where
  toFun x := g * x * g⁻¹
  invFun x := g⁻¹ * x * g
  left_inv x := by
    simp [mul_assoc]
    <;> group
  right_inv x := by
    simp [mul_assoc]
    <;> group
  map_mul' x y := by
    simp [mul_assoc]
    <;> group

def Hom {G : Type*} [Group G] (H K : Subgroup G) : Set (H →* K) :=
  {ϕ | ∃ (g : G), (∀ h : G, h ∈ H → g * h * g⁻¹ ∈ K) ∧
    (∀ h : H, ϕ h = ⟨g * h.val * g⁻¹, sorry⟩)}

def FusionCategoryObj (G : Type*) [Group G] {p : ℕ} [Fact p.Prime] (S : Sylow p G) : Type _ :=
  {P : Subgroup G // P ≤ S.toSubgroup}

def FusionCategoryMor {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {S : Sylow p G} (P Q : FusionCategoryObj G S) : Set (P.val →* Q.val) :=
  Hom P.val Q.val

theorem sylow_conjugacy_normalizer
  (G : Type*) [Group G] [Fintype G]
  (p : ℕ) [Fact p.Prime]
  (S : Sylow p G)
  (P : Subgroup G) (hP : P ≤ S.toSubgroup) :
  ∃ Q : Subgroup G, Q ≤ S.toSubgroup ∧
    (∃ g : G, ∀ x : G, x ∈ Q ↔ g⁻¹ * x * g ∈ P) ∧
    (∃ (T : Sylow p (Q.normalizer)),
        T.toSubgroup = Subgroup.comap (Subgroup.subtype Q.normalizer) S.toSubgroup) := by

  have hS : IsPGroup p S.toSubgroup := S.is_p_group
  have hP' : P ≤ S.toSubgroup := hP

  obtain ⟨g, hg⟩ := Sylow.conjugate_subgroup hP'
  let Q := Subgroup.conjugate g P
  have hQ : Q ≤ S.toSubgroup := by
    rw [Subgroup.conjugate_def]
    exact (by tauto) hP'

  let N := Q.normalizer
  have hN : N ≤ G := Subgroup.normalizer_le

  obtain ⟨T, hT⟩ := Sylow.exists_sylow hN hS
  use Q, hQ
  split
  · use g
    intro x
    rw [Subgroup.conjugate_def]
    exact hg x
  · use T
    rw [hT]
    apply Subgroup.comap_surjective
    exact Subgroup.subtype_surjective

open CategoryTheory

structure FusionSystemObj (S : Type u) [Group S] where
  carrier : Subgroup S

class FusionSystem (p : ℕ) [Fact p.Prime] (S : Type u) [Group S] [Finite S] (hS : IsPGroup p S)
extends Category.{v} (FusionSystemObj S) where

  toFun : ∀ {P Q : FusionSystemObj S}, (P ⟶ Q) → (P.carrier →* Q.carrier)

  hom_contains_conj : ∀ (P Q : FusionSystemObj S) (g : S),
    (∀ x ∈ P.carrier, g * x * g⁻¹ ∈ Q.carrier) →
    Nonempty (P ⟶ Q)

  hom_injective : ∀ {P Q : FusionSystemObj S} (f : P ⟶ Q),
    Function.Injective (toFun f)

  hom_restrict : ∀ {P Q : FusionSystemObj S} (f : P ⟶ Q),
    ∃ (img : FusionSystemObj S),
      (∀ x : P.carrier, (toFun f x : S) ∈ img.carrier) ∧
      Nonempty (P ⟶ img) ∧ Nonempty (img ⟶ P)

def IsFConjugate
  {p : Nat} [Fact p.Prime]
  {S : Type u} [Group S] [Finite S] {hS : IsPGroup p S}
  (F : FusionSystem p S hS)
  (P Q : Subgroup S) : Prop :=
  let P_obj : FusionSystemObj S := ⟨P⟩
  let Q_obj : FusionSystemObj S := ⟨Q⟩
  ∃ (f : P_obj ⟶ Q_obj), Function.Bijective (F.toFun f)

def Aut_F {p : ℕ} [Fact p.Prime] {S : Type u} [Group S] [Finite S] {hS : IsPGroup p S}
  (F : FusionSystem p S hS) (P : Subgroup S) : Type _ :=
  let P_obj : FusionSystemObj S := ⟨P⟩
  { f : P_obj ⟶ P_obj // Function.Bijective (F.toFun f) }

def Aut_S {p : ℕ} [Fact p.Prime] {S : Type u} [Group S] [Finite S] {hS : IsPGroup p S}
  (F : FusionSystem p S hS) (P : Subgroup S) : Type _ :=
  let P_obj : FusionSystemObj S := ⟨P⟩
  { f : P_obj ⟶ P_obj // Function.Bijective (F.toFun f) }

def IsFullyAutomized
  {p : Nat} [Fact p.Prime]
  {S : Type*} [Group S] [Finite S] {hS : IsPGroup p S}
  (F : FusionSystem p S hS)
  (P : Subgroup S) : Prop :=
  let P_obj : FusionSystemObj S := ⟨P⟩

  let AutF_group : Group (Aut_F F P) :=
    { mul := λ f g, ⟨f.val ≫ g.val, sorry⟩
      one := ⟨𝟙 P_obj, sorry⟩
      }

  let AutS_subgroup : Subgroup (Aut_F F P) :=
    { carrier := { f : Aut_F F P | ∃ (g : S),
        (∀ x ∈ P, g * x * g⁻¹ ∈ P) ∧
        (∀ (x : P.carrier), (F.toFun f.val x : S) = g * (x : S) * g⁻¹) }
      one_mem' := sorry
      mul_mem' := sorry
      inv_mem' := sorry
    }

  ∃ (T : Sylow p (Aut_F F P)), T.toSubgroup = AutS_subgroup

def IsReceptive
  {p : Nat} [Fact p.Prime]
  {S : Type*} [Group S] [Finite S] {hS : IsPGroup p S}
  (F : FusionSystem p S hS)
  (P : Subgroup S) : Prop := sorry

end FusionSystems
