module

public import PeakReview.Proofs.MixM4.Part0121

/-! Mixed root 4, leaves 2394384 through 2413853 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrlrrrrrrrllrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b39c2dce1369ae705b39b08d9ce16b9c26b4e71ce0b66cd843671b3366c1738d66b426b6366ce0b6c6cd611b38d9b1c2e71ad8d6c13671ad1b363616b368d9b1b36082db16d89cda2dc46d8b6c4d9b3616e7086e366c2d9b384e6d173708e71b4da1738d9c26ce63671b360b9c6b35a104db1cd6178e6c27368b7846cd8d9b1b360b66c6cd366c13666ce366c16b366cc21cd8d9ac2db1cd84e6d85cdc23669b361b363616b366c3669b3609ccd98d66c2d9ac6b366c105cf0b71365b2399acd685ccd9b09ad6c2db610e6d85cf09b8b646cd6359b360b66b1b36684db1b36705b8e6c208
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrlrrrrrrrllrll part_lrrrlrrrlrrrrrrrllrlr

theorem part_lrrrlrrrlrrrrrrrllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4e5c8d69ad0db16d89b366c2dce11b98b6c4d6cd85b9c20b5a6b46b4d61cb936c5b623972758bb104e969ad1ad361ccd66b42e66cd84d6b616e6c236b36176709d98ba416b4d6366c35ce16dc278bc4798ba4e9682356a6b1b361b9c2f313b317988e95d29ab505ab36366c3b17274ba46ad4d5a826cd8d9b0f31749d2d1ab5356a0b66c6cd872d35a356a6c10
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlrrrrrrrllrl part_lrrrlrrrlrrrrrrrllrr

theorem part_lrrrlrrrlrrrrrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlrrrrrrrlll part_lrrrlrrrlrrrrrrrllr

theorem part_lrrrlrrrlrrrrrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4b73135c96b9c2365a3667316ccd9c26ad42db1726d68bb11d8b93a5d21b39c2d9ce1366c6ce39c1738da6d08d7316ce709b33670b99ad3684135b25b59b09d2ecc46b46cd8d8d9b0b599b361355a17662f313a5d23969ad0d69ac6cd8d9b05b36366c6cd826cd366c6cd82d99acd9846cb670b99b36366135b25b666c208d5a6ad1ab1ab98b5b24d5a16acd58d8dc969ab08e666ce17338d9c26cd39c7382d6c73367046cce70b99c6b4e11b3636366c2e66c6cd84e55b2a16cd8d9c2d9935cc73366c173688d9b1b1b363616ccd6688d9b1b385b349b2ad509ab54ab55a542
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlrrrrrrrll part_lrrrlrrrlrrrrrrrlr

theorem part_lrrrlrrrlrrrrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3636369b0b66c6cd86cd68d9ac135a6b46b46b64d685acd68d66b435a72e46b4e5c82366c6c6d3616ad35a35635a6b4235a6b46b46b4da16b64e5c8d6c8da5ae49ad09b2ad6950b66c6cd86cd8d9b05b36366c366c6cd826cd8d9ac35a6b46b4d682d9b1b361b35a366b411b36366c366c6cd82d9b1b361b36366c1366b51b361ad35a356a6b505b36366c359ad1ab4d6a086cd6366b0d69ad1ad35a0b66c6cd86b4d68d66b4135a72e46b4e5c86d8ba4d6cd16e708d9726e4b738416b4d68d69ad0e5c9b62db11cb936c5d882366b46d1ab64da16cd8d9b0d69ad1acd6826b4e5c8d96c8dc5b3689ad0b5a6b46b4d6872e4db16d88e5c9b4b6c4104
  decide +kernel

theorem part_lrrrlrrrlrrrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrrrrl part_lrrrlrrrlrrrrrrrr

theorem part_lrrrlrrrlrrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrrrl part_lrrrlrrrlrrrrrrr

theorem part_lrrrlrrrlrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrrl part_lrrrlrrrlrrrrrr

theorem part_lrrrlrrrlrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrl part_lrrrlrrrlrrrrr

theorem part_lrrrlrrrlrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlrrrl part_lrrrlrrrlrrrr

theorem part_lrrrlrrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlrrl part_lrrrlrrrlrrr

theorem part_lrrrlrrrlr : start.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlrl part_lrrrlrrrlrr

theorem part_lrrrlrrrl : start.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrll part_lrrrlrrrlr

theorem part_lrrrlrrrrllllll : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlrrrrlllllrlll : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9ce1b39c1b36366c16cd8d9ce0d9b1b3608d9b1b1b3616cd8d9b0d9b1b3609b370d8d9b0b67386cd86cd8d9b04366c6c6cd86cd8d9b0d96cd81b3636369b0d9b1b361b35a366c06d86cd8d8d9b0b66c6c6d3618366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d6c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c365b360d9b1b361b2d90d9b1b361b36366c1b36366c366c6cd80e8d9b1b361b36366c1b36366c366c6cd81b3636738366c6cd8366c6cd86cd8d9b01b40
  decide +kernel

theorem part_lrrrlrrrrlllllrllr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c6cd8366c6c6d9b0366c6cd8d9b06d36366c6cd80e3666cc5b36366c6cd826ce3670b5b1b1b36366c10d9b1b1b1ad9b0d686cd8d8d9b0d9b1b361cb66c071b363636366c6c6cd830d9a6c6d9b06cd8d68d61b36366c6cd835a6c6cd8d9b01c6ce366c6cd8366c6cd8d9b03671b3635a1b36366c6cd80e1ad9b0d68d672d0d9b1b361cb66c1b36366c396838d9b1b361ac6d9b0d686cd8d6c366c6cd8366c6cd86cd8d9b01c0
  decide +kernel

theorem part_lrrrlrrrrlllllrll : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrlrrrrlllllrlll part_lrrrlrrrrlllllrllr

theorem part_lrrrlrrrrlllllrlrl : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b3636738366c6cd82d9b1b361b36366c10d9b1b361ad2d91b36366c366c5b21b36366c35a6b46b4d68366c6cd86b4d68d69ad01b61b36366c366c6cd8366c6cd86cb64366c6cd86d35a366d06cd8d9b0d9ad1b36036c0d9b1b361b36366c1b36366c396cd81b36366c366c6cd8366c6cd86cd8d9b01c6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80e86cd8d9b0d696c8d96cd86b4b64366c6cd86cd68d9b06cd8d9b0d696cd80e8d9b1b361b2d91b36366c365b21b36366c366c6cd8366c6cd86cd8d9b01b40
  decide +kernel

theorem part_lrrrlrrrrlllllrlrr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b38d9b1b0d9c6cd8d9b0399ad361ce366c6c0d9b3873366c1ae70d9b380d9b1b361cb46b4e5c86cd8d9b0d9b1b360d9b1b361cb66c06cd8d6c35b360d9b1b361ad0d9b1b1b36366c1b36366c366c6cd8035b1b3586d36c0d69b1b36366c1b36358d6cd81b38d9b1b360d9b1b36366c073366c6c3671b363668366cd87335a6c06b98d98d9b38730d9b1b361b2e472d9b0d9720d6cd872d1ad39686cd8d9b0d9b1b360d9b1b361cb406d8db0d740
  decide +kernel

theorem part_lrrrlrrrrlllllrlr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrrlllllrlrl part_lrrrlrrrrlllllrlrr

theorem part_lrrrlrrrrlllllrl : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlrrrrlllllrll part_lrrrlrrrrlllllrlr

theorem part_lrrrlrrrrlllllrrll : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccd9b0ae66cd8539c6d3616cb93696d2239726cb916cd9c29b2b64da56d28e5c9b4b644366c6cd8d9b05b36366c6cd826b4d8d9ce1b360b5a6d1b36366c11b38d9b1ad82b671b3635b0535b1b46ce6366c15b4d8d9b1b360a0d9b3615ccd9b0a73366c2e71b36146cd9c2b66ce14e5c9b2d9172d365b221b36366c6cd82d9b1b36366c1366c6cd8d9b05b4d8d9b1b3608d9c6cd8d6c15b38d9b1ad829b4d8d9b1b360ad9b1b36366c140
  decide +kernel

theorem part_lrrrlrrrrlllllrrlr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ae62b6738535ce16cd9c28db15b98a6b98ad9ce14399b361738d9b1b09ce35b1b0b671b3636846cd9c2b99b3614e71b4d85738d69b0a0d9ce15b3670a6ce70b66ce146b98ad7314d9ce15b39c28738d69b0b671b3635a139c6cd8d85b38d9b1ad08e66cd85738d69b0a738d69b0ae71b3636140
  decide +kernel

theorem part_lrrrlrrrrlllllrrl : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlrrrrlllllrrll part_lrrrlrrrrlllllrrlr

theorem part_lrrrlrrrrlllllrrrl : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce369b0b9c6b4d84e71ad8da1738d9b1ad08e66cd85ccd9b09ce35a6c2e71ad3610d6c6c6cd8d9b05b3635a366c6cd826cd8d68d9b1b360b66c6b61b36366c11b36366c6cd82d69b1b36366c135b1b46cd8d9cc16cd8d68d9b1b360839c6cd85ce35a6c2738d69b0b9c6b4d8473366c2e66cd84e66cd85ce366c21ad36366c6cd82d9b1ad1b36366c135b1b46cd8d9b05b3635a366c6cd82366c6cd8d9b05ad36366c6cd826b4d8d9b1b360b5a6c6cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrlllllrrrr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd9c2e66cd84d9b36173366c2367385b36709b39c2d9b384366c6cd8d9b06b4d8d9b1b3606ce366c6b4366c6cd8d9b019b38d9b1b0b671b36366c13671b3635a16cd8d9b1b3608399b3616ce3669b09ccd9b0b9c6b3611b3670b99b361366ce173366c21acd8d9b1b360d9b1b1b0d9c6cd8d686cd8d9b1b36033671b3635a1b36366c6cd81ce35a6c3671b3636060
  decide +kernel

theorem part_lrrrlrrrrlllllrrr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrrlllllrrrl part_lrrrlrrrrlllllrrrr

theorem part_lrrrlrrrrlllllrr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrrlllllrrl part_lrrrlrrrrlllllrrr

theorem part_lrrrlrrrrlllllr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrrlllllrl part_lrrrlrrrrlllllrr

theorem part_lrrrlrrrrlllll : start.l.r.r.r.l.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrlrrrrllllll part_lrrrlrrrrlllllr

theorem part_lrrrlrrrrllllrl : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrrrlrrrrllllrrl : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce364d9b1b60d9c6c9b36366c0cd99b25b33648db1a6cd8d45366c6d86cd8d86cd8d9b0d9b1b36066ce366c366c6cd83671b361b38d9b031ad8d6359cb4366c72d86cd8e5c8335b1ac6cd8d8d9b060d9b1b26cd8d9b05b366d0d8d9366d8db0738e706b360d1b38d92d9b1b246cd8e5366c6d2326cd8d9b0d9b1b360b67386cd86cd86cd8d9ce0d9b06366cd86cd86cd8d9b05b39c366c366c367386cd86cd830d9b1ad2d86cd8d696c86b36365b26d0d66c6cb64d96c81c6cd8d8d9b0d9b1b1ad360e0369c6ce16d38d9c26ab546cad94a6cd8d8d9b0b71b86c6cd84e55ca8d956ca90
  decide +kernel

theorem part_lrrrlrrrrllllrrrl : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb692d95b98a356c8d696b49369b615b4db09cb692da56d8a1b398d9b382d9cc6cd9c135a56b920e569aa72b5395ca1b4b9395395d26d8ae506acd4e59aa1cce4b99c926b4e5c8b67385395c9b4ada51cae53695b28356a72b51ad3972272e4da5728e5c9b2b65039c6cd8e1ce366cd816ce366c70d9c6cd8d9b031b33662b671b3840
  decide +kernel

theorem part_lrrrlrrrrllllrrrrl : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce35b1c2e71b363684d6c5ad89b362d9b11ad8b5a4d9b16cd8839725ccda709b4ae4d94da56ca6cd8b66c50366c71b25b36368d9b1b3609b3636364b66c6cd86cd8d9b36811b4e364b5b1c6c90e71ad361738d6c6d09b38d9b1ad82d9c6cd8d6c11ccd9b0b9c6d36139c6b63685ce366c6b421b36368d9b1b360b66c6b46cd8d9b04d9b1b361b36366d8db016cd8d9b0d9b1b3608da6c6cd8d9b05ad36366c6cd826cd8d6c366d36c1b3702d9b1ad86cd8d9ce040
  decide +kernel

theorem part_lrrrlrrrrllllrrrrr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ce62d9b384d9b385ccd9b08d96e626b4b67384399b26ce366c173364e71b36368272e4b9724366ce173366c26cd9c2e66cd846b98b67384d9ce16cd9c21b38d9b1b360b66c6cd8d9b04d9b1b36366c16d36366c6cd8239c6b63616ce366c6d09b38d9b1b42d9c6cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrllllrrrr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrrllllrrrrl part_lrrrlrrrrllllrrrrr

theorem part_lrrrlrrrrllllrrr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrrllllrrrl part_lrrrlrrrrllllrrrr

theorem part_lrrrlrrrrllllrr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrrllllrrl part_lrrrlrrrrllllrrr

theorem part_lrrrlrrrrllllr : start.l.r.r.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrrllllrl part_lrrrlrrrrllllrr

theorem part_lrrrlrrrrllll : start.l.r.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrrlllll part_lrrrlrrrrllllr

theorem part_lrrrlrrrrlllrll : start.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrlrrrrlllrlrl : start.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b98d9b8369b9839b46e0e674c7398738d6cc6cdb00d96c9ae439cc6cd9c399b606b98d9b60db1ae6074d98d6c7239b31d8d983674c73981cb64d6836c6b9874db0738dc1b38db360d9b1b1ac399b36361b38d9b1b360366ce1ccd9b1b06b98d9b3806cd5a359aad435b1b3581b3670e66cd8d835cc6cd9c0db1ae61cdb03a6c6d8d1b33635b360d9b1ac6b41b38d8d9b1b1ac399b34d86ce366c6cc0366b1b35686b9039b46e1b361b35a6cdb035a6d06d8db0d61ae6366e0da6e60e6d1b836731cd86cd731b36c035c9ad0738dc36635c9ccd9b1b06b4d9b381ad368366b1b35686d8e0db1ae61b4db0738dc1b38d8db1b0e66cd8d86ce366c6cd0366ce1ccdb06b98d9b3806b6366c369b600
  decide +kernel

theorem part_lrrrlrrrrlllrlrr : start.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6e3636635cc6cd86d8d7306cdb0e7036c6d87360db1ae61cda1b8d86e4d9b386ccd8366cc73361b635cc06cdb0e7036c5ae626d8b6c472db1396d21b3670b99b3361366ce173366c235cc5b36709b98b66ce106b98b66ce136c5b3988db16b989b4b6c4399b3361b38d86cd9c399b36071b3670e66cd836c6ce60e0395ca6b946ad4d5a86d35cc366d0ce56d29cb6941b4adb14e5b628e56d29cae50d6c6cd86d8d73066d35b0d9b42872b94e5ca356a6cb6436c5b989b62dcc472b694e5b6283695b629cb69472b94e57286b98b66ce136c5b3988db15b98a6d2dcc500
  decide +kernel

theorem part_lrrrlrrrrlllrlr : start.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrrlllrlrl part_lrrrlrrrrlllrlrr

theorem part_lrrrlrrrrlllrl : start.l.r.r.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlrrrrlllrll part_lrrrlrrrrlllrlr

theorem part_lrrrlrrrrlllrr : start.l.r.r.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ae4d7235a6b4366d86da16b4396d89cb691ae4d721ad8d9b0db1ae60cda6d8736860e5c9cb91ad35a1b3730b66d84d5a1cb6c4e5b62397272e435cc5b36709ae62d9b3846d2d7313696b9880d95a6c6b49b2b64d5b239c5b26ad06ad4d9a6cd836b435a4d5a9ad1ad366c6cd81ce2e7135680db46e1b1ac9b635b0da6d839c6c3666d86b81ccce71b06cd8cd69b44e71b86cc6cd98e66d8366cc6cd9c0d69ad035b29b51c9b535b28d9b01b38d9353666c9b38d0364
  decide +kernel

theorem part_lrrrlrrrrlllr : start.l.r.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrrlllrl part_lrrrlrrrrlllrr

theorem part_lrrrlrrrrlll : start.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrrllll part_lrrrlrrrrlllr

theorem part_lrrrlrrrrllrlll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b8c
  decide +kernel

theorem part_lrrrlrrrrllrllrlll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83366c6cd86cd8d9b04d9b1b361b36366c1a6cd8d9b0d9b1b360c366c6b46cd8d9b066cd8d9b0d9b1b3609b36366c366c6ce740d366c6cd86cd8d9b060d9b1b361b36366c1b36366c365b3606cd8e71b0d9b1b360d9b1b361b36366c06cd86cd8d9b0d9b1b360d9b1b361b36366c0e9d1ce1ce361b36366c1b39c36738366c6cd80d9b0366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360cd9b1b361b36366c11b3635a366c6cd82d9b1b361b36366c1366c6b46cd8d9b066cd8d9b0d9b1b36086cd8d9b0d96c8d9b1b361b2d98366c6cd86cd8d9b06cd8d9b0d9b1b36035b0d9b1b361b36366c1b36366c365b3606cdc366c366c6cd8366c6cd86cd8d9b01ad80
  decide +kernel

theorem part_lrrrlrrrrllrllrllr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ccd9a6c3671b36358366ce1b366c0d731b36707635cc0d9b1b361cb91b36366c365c86cd8d9b0d9b1b360d9b1b361b36366c06cd8d8d9b1b360d9b1b361cb66c0d9b1b36366c1b34d8d9b1b3600d9ab51ace55aa1b36366b0366c6cd8d9b06cd36366c6cd81ccd9a6c3671b3636681ccd66c3671b36360d9b386cd9c06d9c366c366b361b360d9b1b361b3366c1b36366c3666c8366c6cd872d1ad9b0d9721b36358d9b1b360d9b1b361b36366c01b36366ad0db1ad80
  decide +kernel

theorem part_lrrrlrrrrllrllrll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrlrrrrllrllrlll part_lrrrlrrrrllrllrllr

theorem part_lrrrlrrrrllrllrlrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd9b0d9b335839c35b361b359b07383669b346cd8d9b06cd8d9b0db3606cd9b0d9b336606cd3668d9b1b360d9b1b361b36366c0d9b361b3666cc03569ccb51b2ad4d9ad86d85b8e286cd68d66ab40d9b1b33661acd6366c6cd81b636c1b38d99ac366c6cd8d9a0ec6d81b36366c3636cd86b4366c6ccd986b36366c6cd0366c6cd86cd8d9b06cd8d9b0d686cd8d99b30d9b1b34d9a01b35a35672ad50d9ac6cd680
  decide +kernel

theorem part_lrrrlrrrrllrllrlrr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c6cd8366c6c6cd8d9b0366ccd86ce3669b30399b34d86ce366c6b06b670d9b3603b31ce3706b666c371b06cd8d9b0d9b1b360d9b1b361ad06cd8d9b0d99c8d9b1b361b33660d9b1b346cd8d9b06cd8d9b0d9b1b3600d672ad46ad366572a1b358d9ab40d9b1b361cb66c1b36366c365c86cd8d9b1b360d9a6c6cd8d9b01b36366c6cd8366c6c6cd8d9b0399b34d86ce366c6cc06b666c366d1cd83666cd3661cd8e7039b6361d8db1c0db38738d86b666c366c1b36366c35b360d9b1b361b2d601b358d9ab50d6c6cd80
  decide +kernel

theorem part_lrrrlrrrrllrllrlr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrrllrllrlrl part_lrrrlrrrrllrllrlrr

theorem part_lrrrlrrrrllrllrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlrrrrllrllrll part_lrrrlrrrrllrllrlr

theorem part_lrrrlrrrrllrllrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b39c2d9b384d7385b36708db16b989b62d7310d9c6cd8d685b36366c6cd82738d9b1b0b671b36366c11ccd9b0b671b36361399b361738d9a6c20d9b385ccd66c26ce70b66ce11ae62d9b384dcc5b39c21b36366c6cd83669b1ad9b0399ad361b38d9b1ac0e8e71b363616cd8d9b1b3609ccd69b0b671b3635840d9ce16cd9c272d9b0d96c8e5c9b2d906b4e5c8d69cb90d9b1b361cb91b36366c397206ce366c6cd82d9b1b36366c13671b36366c19b36366c6cd8239c6cd8d85b38d9b1ad09ce366c6b433671b3635a181b3670b66ce1367385b36708d7316ce709ad397235a72e40d9c6cd8d9a16cd8d9b1b3609b38d9b1ad0cd9b1b36366c11ce3669b0b671b3635a139c6cd3619b38d9b1ad080
  decide +kernel

theorem part_lrrrlrrrrllrllrrrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73359b0b9c6cd361366cd8673359b08d9b385ccd9b09b3670cd9b3610d9a6c6cd8d9b05b3635a366c6cd826cd8d99b30cd9b1b34d9a11b36366c6cd82d69b1b36366c1366c6cd8d9b066b36366c6cd820e66b361738d9a6b09b366c2e66b3611b366c2e66cd84d9b385b366c21b34d8d9b1b360b66c6cd1b36366c1366c6ccd9866cd8d9a6cd08d9b1b36366c16b4d8d9b1b3609b36366c6cd83366c6cd8d9b040
  decide +kernel
