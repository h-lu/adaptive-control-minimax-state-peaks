module

public import PeakReview.Proofs.MixM4.Part0123

/-! Mixed root 4, leaves 2433617 through 2452579 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrrlrllrrl : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae70b5b136cc5ad988d5a9ad439c6c5b8d89b4d8db60b69b1b11ccd8b66c4e5b172d882d6c5b3626d98b6c46ad4d6a1b8d8b66c4d9b1b16d8d88d9b16cd89cb62d6c4136cc5b989d2e91ad35a1ad3636cd82d66c6c4d99b3635a16ccd9b1ac235b16b626d92db105e4ba4e5c8d69ad0d9c6c5b8d89b33669b0b666c46b62d6c4ec5d208
  decide +kernel

theorem part_lrrrlrrrrlrllrrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce70b67384e66cd85ce366c2367385b3629ccd9c2d73850e71b361738d89b3635b1b60b66c6b635b04738d9c2e71b1366c6d8db05b3636c6d820d9ce173362733670b99b3846cd8ad9b14d9ce16b98a1ce36371b0e71b4d86ce369b40b9c6c5b8d89b38da6d0b66c6c40e71ad3685ce35a6d09cb669b0b96cd3611ad9b0b7314ecc5d9886b6368d9b1b360b5b1ad1b36366c1366c6cd86cd8d9b05b363668d9b1b3608d6c6c6cd8d9b05ad8d8d9b1b3609acd8d9b1b360b59b1b36366c1073366c2e66cd84d6b3616b59b08db385b4a74ba4369b1b36366c16b4d8d9b1b3609b36358d9b1b360b66c6b1b36366c11b4d8d9b1b360b69b1b36366c13671b3636685b38d9b1b34202
  decide +kernel

theorem part_lrrrlrrrrlrllrr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlrrrrlrllrrl part_lrrrlrrrrlrllrrr

theorem part_lrrrlrrrrlrllr : start.l.r.r.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrlrrrrlrllrl part_lrrrlrrrrlrllrr

theorem part_lrrrlrrrrlrll : start.l.r.r.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlrrrrlrlll part_lrrrlrrrrlrllr

theorem part_lrrrlrrrrlrlrll : start.l.r.r.r.l.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrlrlrl : start.l.r.r.r.l.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cda370d9b0d9b1b361ae6366ce06d8d6c366d80d935cc6cd86d36c1b36c39c1ad399b1b6360d9b1b361ae6366c07235cc5b39c26d8b673116d8ad7314db15ae6287336c3671b0d9b3873366c0b673873361ae6366ce051b3670e66c35b1b3982b5cc5b3626d8b66c44d9c6c6cd873366c39c6d817336371b0d9b3873366c0a0d96c9b2da45ad935b226d8d9b0db1ad82b66c6cdb051b6366c369b60b66d1cd84d9b1a6b6366c16d8d9b0db1ad8226d2b6c536c56d8a395b29b2b69435cc5b3626b62d9ce116d8b5b136c5ad888db16b626d8b5b116d2db1365b6226cd8d9b0d731b36702b5b16cd89ad8b6738440
  decide +kernel

theorem part_lrrrlrrrrlrlrlrr : start.l.r.r.r.l.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cae535728d5a9ab50da5b626cb69172d935b22365b626b645cb64d7226b6366c369ad82b6c5ad89b2db110d5ca6ad46ad4d5a86d2b6c53695b628e56ca72b65072b65395ca35729ab9436c56b98a6d8adb146d2b6c53695b6280d5a9ab51ad4d5a86b935a2d5a9ab506ae5356a356a6ad4396d26b645ad935c886ad4d5a8d5a9ad0d5ca72b946ad4d5ca0d5a9ab51ab5356a1cada5395b28e5729cae500
  decide +kernel

theorem part_lrrrlrrrrlrlrlr : start.l.r.r.r.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrrrrlrlrlrl part_lrrrlrrrrlrlrlrr

theorem part_lrrrlrrrrlrlrl : start.l.r.r.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlrrrrlrlrll part_lrrrlrrrrlrlrlr

theorem part_lrrrlrrrrlrlrrl : start.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrlrrrl : start.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb64e5b22d5a9cae50da6b61b635cc16cd8d9b60a369ad86d36c15b2d9396c89b36366c35cc6cdc0b69ad86d8d6c143695b629b62b6c51cada53695b6286ce62d9ce1367385b36708dc95ae629b398ad9ce141b62b5cc536c56b98a3695b629b62b6c50d9ce1ccdc1b39c366ce05ae62d9ce1367316ce7088356a6ad46b4b5a46cb712d691ae4d722d69ad1366c6cda15ae4e5b221cae5395b28d5a9ab9435b456cb6c49ab54395b29b2b69472b94e56ca1b62b5cc535cc56ce70a3695b629b62b6c500
  decide +kernel

theorem part_lrrrlrrrrlrlrrrr : start.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab5356a35a6b50d5a9ab946ad4d5a8356a6ad46ad4d5a872b65395b28d5a9ab940d5a9ab51ab535a1ab94e5728d5a9ab941ab5356a356a6ad4395b29cad946ae5395ca0366b46cd86ad4d5a8d69ad41ad4d6a369ad0d5a9ab51ab5356a06b4d68da6b4356a6ad46ad4d68356a6b46b4d686ad4d5a8d5a9ab500
  decide +kernel

theorem part_lrrrlrrrrlrlrrr : start.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrrlrlrrrl part_lrrrlrrrrlrlrrrr

theorem part_lrrrlrrrrlrlrr : start.l.r.r.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrrrlrlrrl part_lrrrlrrrrlrlrrr

theorem part_lrrrlrrrrlrlr : start.l.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlrrrrlrlrl part_lrrrlrrrrlrlrr

theorem part_lrrrlrrrrlrl : start.l.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlrrrrlrll part_lrrrlrrrrlrlr

theorem part_lrrrlrrrrlrrlll : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrrllrll : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd9c2e66cd84d9b385b366c2367385b36709b39c2d9b384366c6cd8d9a1b3636cd81ce35a6c3671b363581738d69b0d9c6cd8d68399b361ccd9b02399b361738d66c26cd9c2e66cd846cd9c2e66cd84d9ce16cd9c21b36363669b1b0e71b34d86ce366c6b40b671b36361b3636cd81ccd9b0e71ad3604366ce173366c26cd9b0b99b3611b39c2d9b384d9b385b367086cd8d9b1b360b66c6cd8d9b04d9b1b36366c16cd8d9b1b3608d9c6cd8d685b36366c6cd826cd8d9b1b360b66c6cd8d9b041b3670b99b361366ce16cd9c2367385b36709b39c2d9b384366c6cd8d9b05b36366c6cd826cd8d9b1b360b66c6cd8d9b046ce366c6b42d9b1b36366c13671b3635a16cd8d9b1ad080
  decide +kernel

theorem part_lrrrlrrrrlrrllrlrl : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce35a6c2e71b34d84e71b361738d69b08e66cd85ce366c273366c2e66cd843669b1b36366c1b3635a366c6cd81b36366c6cd8366c6cd8d9b016b36366c6cd82d69b1b36366c135a6c6cd8d9b05ad36366c6cd820e71acd85b38d9a6b09ccd9b0b9c6cd8473366c2e71acd84d9b36173366c21b34d8d9b1b360d9b1ad1ac366c6cd8d9a1b36366c6cd80b66c6cd8d9b06b4d8d9b1b3606ce3669ad0d9c6cd8d6810
  decide +kernel

theorem part_lrrrlrrrrlrrllrlrr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x738d9a6c366c6d9a0d9b3873366c0b99b361ce359b06ce70d9b381366c6b1b1b66c3586cd8d9b1b360d66c6cd8d9b016cd8db360d9a6c6c3671b36361b36366c6cd023671b586cd8d86cd9b0e66b3605ccd66c3671b58367386cd9c09b668d6366b0d9b1b36366c1b34d8d82d9a6c6c6d9a361b38d9b1ac366c6cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrlrrllrlr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrrlrrllrlrl part_lrrrlrrrrlrrllrlrr

theorem part_lrrrlrrrrlrrllrl : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrrlrrllrll part_lrrrlrrrrlrrllrlr

theorem part_lrrrlrrrrlrrllrr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d2db1396d2396d272e4367385b36709ae62d9ce11ae62d9ce136c5ae620db16d89b2db11b4b6c4e5b21b3670b99b361367316cd9c2367316cd9c26d8b67310397272e472e4e5c86b98b67384dcc5ae6236c5ae626d8b6c41cb693972397272e435cc5b39c26d8b6c46d8b5cc4db16d880e5729ae51ab94d5ca1b62d6c4db16d88db15b629b4b6c5072b694e5ca395ca72b9436c5b3989b62db11b62b6c536c5b6281cae5366c6cd8365b26cd8d9b036c5b626d8b6c46d8adb14db16d8a0e5729ae51cae539721b62db136c5b6236c56d8a6d8b6c500
  decide +kernel

theorem part_lrrrlrrrrlrrllr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlrrrrlrrllrl part_lrrrlrrrrlrrllrr

theorem part_lrrrlrrrrlrrll : start.l.r.r.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrrrlrrlll part_lrrrlrrrrlrrllr

theorem part_lrrrlrrrrlrrlrl : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrrlrrlll : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ccd9b0b9c6cd84e71ad3685ce35a6d08e66ce173366c2738da6c2e71b4d84369b1b36366c16b4d8d9b1b3609b3635a366c6cd82d9b1ad1b36366c11b36366c6cd82d9b1b36366c135b1b46cd8d9cc16b6368d9b1b3608399b36173366c2738d9b0b9c6cd846cd9c2d9b384e66cd85ccd9b086cd8d9b1b360b66c6cd8d9b04d69b1b36366c16b4d8d9b1b3608d9b1b36366c16cd8d9b1b3609b36366c6cd82da6c6cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrlrrlrrllr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b39c2d9b384d9b385b36708d7316ce709b39c2d9ce10d9c6cd8da16ce366c6cd826ce366c6b60b66c6cd8d9b04738da6c2e71ad8d84e71ad8da16ce366c6b420d9b385b36709b3670b66ce11ae62d9ce1367385b39c21b38d9b1ad0b66c6cd8d9b04d9c6cd8d685b36366c6cd8239c6b4d85b38d9b1b09ce35a6c2d9c6cd8d6840
  decide +kernel

theorem part_lrrrlrrrrlrrlrrll : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrrrlrrlrrlll part_lrrrlrrrrlrrlrrllr

theorem part_lrrrlrrrrlrrlrrlrl : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x738d9b1b42d9c6cd8d684d9c6cd8d6c16ce366c6b608e71b4d85ce35a6c2738d6c6b42e71ad8d684366c6b61b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11ad8da366c6cd82d9b1ad1b36366c1366c6b61b36366c16cd8d9b0d9b1b360839c6b4d85b38d9a6b09ce35a6c2e71ad35a11ce366c2e71ad36139c6d361738d69b086cd8d68d9b1b360b66c6b46cd8d9b04d9b1ad1b36366c16cd8d68d9b1b3608d69b1b36366c16b4d8d9b1b3609ad368d9b1b360b66c6b46cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrlrrlrrlrr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x73366c2e71b34d84e71b4d85ce35a6c2366ce173366c273366c2e66cd8435a6c6cd8d9b06cd8d68db3606cd8d9b1b360d9b1b36366c05b36366c6cd82d9b1b36366c1366c6cd8d9b05ad36366c6cd820e71ad3616ce366c6b09ce366c2e71ad3611ccd9b0b99b361366cd85ccd9b086cd8d8db360d9b1b346c366c6cd8d9b06b36366c6cd80b66c6cd8d9b06b4d8db3606ce366c6b43671b36366810
  decide +kernel

theorem part_lrrrlrrrrlrrlrrlr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrrrlrrlrrlrl part_lrrrlrrrrlrrlrrlrr

theorem part_lrrrlrrrrlrrlrrl : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrrrlrrlrrll part_lrrrlrrrrlrrlrrlr

theorem part_lrrrlrrrrlrrlrrr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x72da4e5c8e5c9cb90d7316ce709ae62d9ce11b62db136c5b620e5b6272d91cb939721ae62d9ce135cc5b39c236c5ae626d8b6c40e5b49b35a366b41b368d9b4366b51b35a06ce70b67384d9ce16ce708d7316b9c26ce70b673841cb9397239726cda366d035ce16ce709b39c2d9ce11b98b5cc4dcc5ae62035729b3636472e4d9b1b3606d2db136c5b623656d29b4b6c5072b94d728d5a9b2d90db16d89b62db11b4adb14da5b6281b36366c366c6cd86ad1b35a0d9b1b361b36366c35a366c6cd86b036c5b989ab539728d5a9cb941ab5356a359ad1357272b946ad4e57280d9b1b26cd6366c1b36366c366c6cd81b62db137316e6236c56d8a6ad4e5728d69ad100
  decide +kernel

theorem part_lrrrlrrrrlrrlrr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrrrlrrlrrl part_lrrrlrrrrlrrlrrr

theorem part_lrrrlrrrrlrrlr : start.l.r.r.r.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrrrlrrlrl part_lrrrlrrrrlrrlrr

theorem part_lrrrlrrrrlrrl : start.l.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrrrlrrll part_lrrrlrrrrlrrlr

theorem part_lrrrlrrrrlrrrll : start.l.r.r.r.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrlrrrlrl : start.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b98d9b38369b60d9b61b835c9ccd66c3671b06cdb0d9c6c35cc6cd9c0366d1b83666c6d8d86cd98e66cd81b366399b360da6b6074cd6c63674c36749b336c366c6c0736360d9b61b86e361ccd9b0d9c6d60d9cc6cd9c0d731b36706d36c06d8db0e706b98d9b38369b60da6d8738359b1b1b35873359b0d9c6d981ccd66c3671b0d9cc6cd9c039b46e039b46e1b361b370d99b0d6c6cd9c0db1ae61b36c0736361ae6366cd8369b60d9b61b835c9ccdb0d9b1b07336371b0d731b36700dc6c1b62d9cc4db16b988da5b626d2db10d9b361b38db06ce6366ce05b398d9b3836c6b98236731b366c1b635b05b62d9b3136c5ad886ce36c366c6c366ce1ccd9b02d9b386ccdb06b98d9b38180
  decide +kernel

theorem part_lrrrlrrrrlrrrlrr : start.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8b5cc4e5b62396d89ae4366ce1ccd86d8d9cc16d8d9b30d9b608d9cc6cdb06d36c16d8d730e6d09b33636c6c36731b366c0b66ce1b3361b6367304396d26b91ae4d686d8b673136c5b623696d89cb6c41b4b6c4e5b48e5b49ae4366cc5b366c26d8b67311b62d9b3136c5b62035729ae51ab5356a1b4b5b1396d88e56d29ae506d2b6c5396d28e56d29ab9435cc6cdb06d36c16d8ad7314d96d8a06ad4d6a356a6b4396d272e46ae535ca0d5ca6b51ab5356a1b4b6c4e5b62395b629cb6500
  decide +kernel

theorem part_lrrrlrrrrlrrrlr : start.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrrrlrrrlrl part_lrrrlrrrrlrrrlrr

theorem part_lrrrlrrrrlrrrl : start.l.r.r.r.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrrlrrrll part_lrrrlrrrrlrrrlr

theorem part_lrrrlrrrrlrrrrl : start.l.r.r.r.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlrrrrlrrrrrl : start.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cda370d9b0d9b61b38d86b98d9b381b635cc369b6039c6c35cc6cd9c1b4db06cdb0dc1ae4e66d86ce360e66c6ce361ae6366ce01b8e0d7316cd9c26d8b5cc46d8b6c4db16d8873359b0d9c6d8366ce1ccd9b02d9b385ccd9b09b3670b99b36106cd9c2e66cd84d7316cd9c236c5b39c26d8b5cc43671b586cd8d86cd9b0e66cd3605b366c3671b60d9cc6cd9c08396d89cb691ae4d721ae6366e0db1ae60b69b61cda11b635cc366d82d96d89cb690d9b1b361ae6366ce05ad8d9b8369b60872db1396d2397272e435cc5b36709ae62d9ce11b62dcc4db16e620db16d89b4b6c472da4e5b486cd9c2e66cd84d9ce16cd9c235cc5b39c26d8b673100
  decide +kernel

theorem part_lrrrlrrrrlrrrrrr : start.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae4d68d69ad0da5b6272db11cb6935c8396d89ae46b935a1b62d9b384db16b623696d89cb6c40d69ad1ad366c6cd81cb69397235c9ae41ae4d68d69ad0da5b6272db11cb693972035a9b51ad35a1ad35a356a6b506ad4d6a356a6b50e5b49ae46ae535a81b3634d9b1b360d9b1b361b36366c0d69ad1ab5366c68356a6cd8d1ad366c6cd81ae4d72356a6b500
  decide +kernel

theorem part_lrrrlrrrrlrrrrr : start.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrlrrrrrl part_lrrrlrrrrlrrrrrr

theorem part_lrrrlrrrrlrrrr : start.l.r.r.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrrlrrrrl part_lrrrlrrrrlrrrrr

theorem part_lrrrlrrrrlrrr : start.l.r.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrrlrrrl part_lrrrlrrrrlrrrr

theorem part_lrrrlrrrrlrr : start.l.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrrlrrl part_lrrrlrrrrlrrr

theorem part_lrrrlrrrrlr : start.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrrlrl part_lrrrlrrrrlrr

theorem part_lrrrlrrrrl : start.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrll part_lrrrlrrrrlr

theorem part_lrrrlrrrrrll : start.l.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4ad96c94ab696b495cb92e6724a54
  decide +kernel

theorem part_lrrrlrrrrrlrll : start.l.r.r.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce8c
  decide +kernel

theorem part_lrrrlrrrrrlrlrl : start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b361b360e366c6cd86b9366c1b36366c366c6cd81c366c71b26cd9b0d9b06cd8e364d9b1ad86cd81d8366c6a72d8d65b21b36364d9b1ad81b61b3635366c6c8e0d9b1b35b06cd869b36366366c6c3646cd8d9b0d9b1b360cd9b1b361b36366c1b4c1b366d0d8d9366c6ce706cd834d9b1b1b2738d8e71b0d9b1b06cb6606cd8d9366c6cd83666c6c9b34d9b0d9b035b0d9b1b266cd8d9303671b25b38d9256cd8d92d9b1b1b26a28
  decide +kernel

theorem part_lrrrlrrrrrlrlrrl : start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae4b5c98d9b3616cd9b0c365b49ad8d4d672d0397273366c172e4e66b63831ad2d690d9b1b1b2e46d368da365b26d06b4d9b0e5c9cb90d9b1b361b2d935a6b406cd8d4d9b1cb90d9b1b26cd8d69b406d38d92da6c6ce70d84d9b85b26cd8a6cd8b66c4da6d86d36c16d3688399b25ccd9340
  decide +kernel

theorem part_lrrrlrrrrrlrlrrrl : start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b34e71ce0b66738e706366c6cd8e705b339c7382359ce3616cd9b0c6b39c6c2d9b8d84366c7386cd8d9b05ce39c366c6cd831b3639c366c6cd82e71ce1b36366c18738e366c6c2e71c6cd8d8639c6e1b36366c1738d8d9b1b360c0e717389b362d9b11b2d935a6b4399cc5b3708738d8d9b1b360b66c6cd8d9b073072e4e5c8d9b17388da6d1b4d86e2dc4d69ad039c5ad1b362e711b4d8d9b0d9b16cb6406e370d9b0d9b1b360ce71b361b398e67306b98e0dc6c6cd86cd8d9b05b8d9b0d9cc733983698366c6b61b363619b3635b0d9b61b86d0d7461b36366c366c6cd82d9b1b386d8e36c70e6c74d81b4e00
  decide +kernel

theorem part_lrrrlrrrrrlrlrrrr : start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3398b667318d9a738e705b34e71ce0c357316ae630d9b1b1b3616cd8e366c6c31aad50e5c9c9b2e46b4d68d68d996b41cb93972366c5b36235a6b46b4d68732e64dc5ce206cd8d8d6c5c8d69ad1ad1b2d935a06ce70d9b0d9b1b0cd9b1ac6cd8d87338c3655b2b40
  decide +kernel

theorem part_lrrrlrrrrrlrlrrr : start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrrrlrlrrrl part_lrrrlrrrrrlrlrrrr

theorem part_lrrrlrrrrrlrlrr : start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrrrrlrlrrl part_lrrrlrrrrrlrlrrr

theorem part_lrrrlrrrrrlrlr : start.l.r.r.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlrrrrrlrlrl part_lrrrlrrrrrlrlrr

theorem part_lrrrlrrrrrlrl : start.l.r.r.r.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlrrrrrlrll part_lrrrlrrrrrlrlr

theorem part_lrrrlrrrrrlrr : start.l.r.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4da2d9b8d86cd9a135a5b48e71c6c6ccd9c16b48d725ad26b39c6c2d9b3611ad2d691ce38d9b0b9c66ce1355a836b1b46cd9b0db0738da70738d8d8d9b1b3639c0db1b1b8d8d9b360366c6b986cd36c366e3601cce70d6c1ce3a70db0d9ce361b366c1b339b1b8366e3606d368d6cd1b580da9b46d536a1b38d9b00da5b26b662db11b8b646b4d9b0da6b982d9b11ad2da4d9b316b588d726ba435a6cd9c16b4d9b309b4b640e719b1b33661b39c366c371b1b366c06b9366e0da6b981b4d730d68dd1b34d9b036741b38da3986b98d68d99b363706cdc6c0d9b46e8366c69b3635a1b3638d9366b1b3606ccd399b20d57338d26ad9b1b11aae666e3611b53681ad368ad4d9b15b52834
  decide +kernel

theorem part_lrrrlrrrrrlr : start.l.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrrrlrl part_lrrrlrrrrrlrr

theorem part_lrrrlrrrrrl : start.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrrll part_lrrrlrrrrrlr

theorem part_lrrrlrrrrrrlll : start.l.r.r.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce38d9c2d9b1b1b36139c7386cce705b3639c366c6cd82399c9ce3705b3393671b3608d9c69b36361b36364d9b1b3605b334d9c6c88d9b1b1b3616cd8d9b0d9b09b36366c366c6cd82d9b1b361b36366c11b36364d9b1b360b66c6c6c9b36366c366c11b36364d9b1b360b66c6c9b36366c1366c6c96cd8d920b9697339256cd8d92d99b24a4
  decide +kernel

theorem part_lrrrlrrrrrrllrl : start.l.r.r.r.l.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad2d724d66cd85ae71a23716c8e5a6cd85b33939c6d826b2da42d725b49ad98bb11b2d91b2d93671b60b65b26ccd9b04d9684
  decide +kernel
