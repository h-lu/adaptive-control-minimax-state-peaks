module

public import PeakReview.Proofs.MixM4.Part0024

/-! Mixed root 4, leaves 489421 through 509390 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllrrrrrlrlr : start.l.l.r.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b368d9c35a6d1ace82b66c6d361ad4d8d6a6c14d9b1ccd856ccd98d699b30a3671cc6ce39856b53635a9b0d6a6c6b5360a6cd8d9b0ad99b31b33661435a6d1b4e1ad35a35a6d06ad4d68d6a6b0d995b4c86cd8e66c3699b31ad34da6056cce6366730b5a9b1b5361ad4d636a6c135a6b45b3398d99cc22366c6cd1b4d8d69b05b2d4d996b226cd366c2d66b3611b34d635a6c6b360b59ac6b2d9a13569b2d91b5886b53635a6c35a666ad4da0b5a66b4c6b53635c9b071359b1b336616ccd98d96cd8235a6c6b9361ab5368d6c9b416b32d64d726c5cb4d226ccd63666cc2d66b1b34d9a1070
  decide +kernel

theorem part_llrllrrrrrlrl : start.l.l.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llrllrrrrrlrll part_llrllrrrrrlrlr

theorem part_llrllrrrrrlrrl : start.l.l.r.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3668b59b36135b1b23696cd689b366c0d66c6b4cd616cd8d666b09ad62d9b3446b3668b66c6cd84e5ad883366cd16cd9a272e46cd68b5ac4e5a1b36365b2365b26ad436c6d60b66c6cd86cd8d96c1b36c118
  decide +kernel

theorem part_llrllrrrrrlrrr : start.l.l.r.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad34d98d69b46b4d82d69a6b31ad35a35a6c1366c6b3616cd8d66c2359b1b336616ccd98d66c6cc26b36365a8d9b1b3610d5a9ad1ad35a1ae4d68b56a72d05ad362d6a6b435c9ad16b4d889ad34d98d69ad1ad360b5a69b4c6b4d68d69b046b4d68d9b0d6a6b46b4da0b5a6b46d3586ad4d68d5a9ad04d9b1b4cd85b3358d69a6cc20d9b1b60d9a6cc6cd8d9b05ce326cd8d9b0b9b1cd846ccd98d9b1b342d96b46b2d644d6c6cd85b34d9b086cb4da66d30e6c6cd83c738359ac6cd3661ad4d6a0d8d69b1b361ab53635a9b06b358d5a6ac39c1b363666b0d66b1ad36606c1ba396d40
  decide +kernel

theorem part_llrllrrrrrlrr : start.l.l.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrllrrrrrlrrl part_llrllrrrrrlrrr

theorem part_llrllrrrrrlr : start.l.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrllrrrrrlrl part_llrllrrrrrlrr

theorem part_llrllrrrrrl : start.l.l.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l (by decide +kernel) part_llrllrrrrrll part_llrllrrrrrlr

theorem part_llrllrrrrrr : start.l.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7d3d36c38d0c9f2a5464
  decide +kernel

theorem part_llrllrrrrr : start.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrllrrrrrl part_llrllrrrrrr

theorem part_llrllrrrr : start.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrllrrrrl part_llrllrrrrr

theorem part_llrllrrr : start.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r (by decide +kernel) part_llrllrrrl part_llrllrrrr

theorem part_llrllrr : start.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r (by decide +kernel) part_llrllrrl part_llrllrrr

theorem part_llrllr : start.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r (by decide +kernel) part_llrllrl part_llrllrr

theorem part_llrll : start.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l (by decide +kernel) part_llrlll part_llrllr

theorem part_llrlrl : start.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ae71ce178fa82367ce1ce10
  decide +kernel

theorem part_llrlrrlllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d6ad3636646cd366c37074cd583553e8c68dd1b3c87586ce1ad35a8d5b8e34366d1b41ecc38ece70db06bce03b361da6d03ae476ce074f035a6ad1acd8b46b4da35a06adaa1d6399a3b36346cda3426cad9935a8d9b1b14d97389ad91ab64d6a2365a6b1ccd349cad9c4e5728b55b349b32d9c44e716a3596cd31b2d910e5b2a6b5a7446b334d9699ad36206cae71e168d9acd168d6a6d1aad09b9789e46b4e82ec56a6b13a716c8d5aa6ccad9c5474d6a835a90
  decide +kernel

theorem part_llrlrrllllllr : start.l.l.r.l.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x72b358ea6d9951b862f35ad0d87368d879391b33638d9936746ad6356a1b39c0d66ad1acd5a8732d9837387381b8e39366c68da793986ce9e41e3706b535a8d69ad4366c6cd80e5a5ad27536722ecc771c1ec0ecc768e0d6a5ab993a1ccda601d4b67370dc39b1c1e5c83ac6b1e71b0dc6c1bad361b4d806b58d7327436b1b4e072ae54e65ca8db1c5738dc29ab66368b66e1ad8690d9b953572a0dc707b13398f54710
  decide +kernel

theorem part_llrlrrllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.l (by decide +kernel) part_llrlrrlllllll part_llrlrrllllllr

theorem part_llrlrrlllllrlll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d6a5d38e28d66b5a50e6c2ecaf11b3c715b286db04d365acd62c6cd8cd6a6872d4e5b36306cd89a9ab568d39a39c6359ac59ad6351ad4d39c0d9b0bc50e7471b385d938d695e38a3b171ad6943a6d1d35a09b1cb4e4d68d6a2b56b358b46cd8cd69b21ad4d6cd8c1b4e369b416a0db0
  decide +kernel

theorem part_llrlrrlllllrllrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cab958e55ca8db15b35c2c5b4acd9b15a0
  decide +kernel

theorem part_llrlrrlllllrllrrll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d968b4db1b466b49aab46cd2369b0d6c71c9ad368d58d69ac1366d1b361b36361b2d9b0db36074d93a398da73646ce0d69cb46d361b358b69ad01cb935c8d9b0d696d26cad691b3606cd8cd98d6366c66cc635a746c6cd68d9c1b46ccd8d9b1ac306cce4e8d9c71d8e1b32d9b0e58369b46cd86ad53568d69ad035a6ccd3671b81acd356a6ad4366d01b386cd8d98db0d5a4d66c6cd8d86cb63568359b3361ad35ac0e99b3636636c35691b359b3603566cac72ce586cd5a3566d2c08
  decide +kernel

theorem part_llrlrrlllllrllrrlrll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad65ac8db1b435a6b4d68730da5b49ad1ccd86ccd693696d235a1b4e1d5c366c6cd0c3996cd86d9b06d8e46b4d8d98da6b46cd83669b1d33610dad8da1b4e70763538e64d6c6d0d69b2d35687381d9b0f23665b3661b1b5a340d695a9b362b51acd8b4d6c6b45c86cad3669b3456a35a6ad4ad40e70
  decide +kernel

theorem part_llrlrrlllllrllrrlrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4e8d9b50d7383ccd86b1ad1ce31ad8db03a71d4e1b398733359ad1399b622d66b16d8a6b62d6c435b38c6e6466cd698e66b6230366d9b071cc6cd6a366c39b36075a333a71c365ad26d391d34e1ad4d96b48d9d3403c9b5b1d06cd8d6c36c9b46ce1b63a06b4eb360d99b1ad2d9b0e66cd80365ce86b469b2d68d689b2e9d0d96c8d365ad1b2d911b35a366ad0e71b360d8da6c6b4da135a6b46cad356874e8d69ad41b1ad35a356a6b5086ab653995b338b0dc6c69b4d89ae74368e6356b51ad180d9ac6b60
  decide +kernel

theorem part_llrlrrlllllrllrrlrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrrlllllrllrrlrll part_llrlrrlllllrllrrlrlr

theorem part_llrlrrlllllrllrrlrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1bccd83969d9b46cc0f2c39d66cc1c3b269a6adb1c398d591b363639b0d68d9c6c6d11ad35a3c9a68366b1b360eb6361e61b6c6c36ce074f30e707662ed8d876703a741ab568d5b3626c35b1ad06ce0
  decide +kernel

theorem part_llrlrrlllllrllrrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrlllllrllrrlrl part_llrlrrlllllrllrrlrr

theorem part_llrlrrlllllrllrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrlllllrllrrll part_llrlrrlllllrllrrlr

theorem part_llrlrrlllllrllrrrll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72d363698d69cb472d36838d996b1b362d66863669ad33619acd9688b666b4cd15b33668a6b3568b6a50d69ad8b46b4da1b358b69ad06cd61b4d8b5a6c35a6d16cc8d872d363698d9b4c5d2d368363665ac6cd8b664616b4e36369ad1b30e3666c6cb613666b4cd19b3365a223669b3361ad355a86d3686d368e1b32d636696cd0d66cc64d69b3361ab4d56a0d66cc6acd61b4da06b4d68d5a9ad04
  decide +kernel

theorem part_llrlrrlllllrllrrrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8db0d9b1b0d9ad1b361cd9b03a69e4731b3a68d9c1ad35a3668d9a5b36035a6b46c6b4e5a368366c66cc66b638d9b1ad0c6cccd98b59a6cd8d843966cd86cd98e3670d96cd86d9b01ad358d68d5b49ad1b3606b4d99b26ccd9835a6cd86c0e4d9b1cc6d86d9b06ccd8d9b1b0d96c6ad06b3666cc35a6b581b8d8e366c731b61a8d66cd3666c06ae58d6a356b1ad304
  decide +kernel

theorem part_llrlrrlllllrllrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrlllllrllrrrll part_llrlrrlllllrllrrrlr

theorem part_llrlrrlllllrllrrrrll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad362d698e5c9ac5ad3623b46c4d9a6b4cd873b08d99a6b4d3586cb6355b21b58dac0da6d871b1ad35a1b336d0d68ec687386ad35a6b0d9ad826b362d698e5c9b16b4d88ed1b11ab535a35a68d69ad16d35a0d65a6cccd13669ad3361b2d3665b203566a9cb351cacd58db166cb02
  decide +kernel

theorem part_llrlrrlllllrllrrrrlrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d38
  decide +kernel

theorem part_llrlrrlllllrllrrrrlrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b33669ad863671acd68c3359b16ad98c9b362d9ac435b3631b99866cd9a63666ad6308d9a6b61ad3586d8d6b06b91acd98b5ac4da5b21b363366c6b35836716ce30d9b3361cd6c1b2d90738356cd89b646b8db13706b54db2356cd89b7106d2e4d68d69b0d9ad16b58a6cb91b4b6935a0c3656ad49b2b651b361b2b5693656ca366c0d9b16d4a6b362d46b4b4ea6d21b635a6371b1b522d69b4b66c41ad62b694e5728e5726b4366b46da1ad16ad4e57281b536938f18d66d16cd89cda474da4f035a6b1ad31cb9362d6a6b406cb9365b2366c356a6b2d646d80
  decide +kernel

theorem part_llrlrrlllllrllrrrrlrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x752b6b14db1728d66d1729b4e4356b466cd365b09b3636b116cd62d6b14d9b1728369b471972b535a1b356359ad0e70d8b6c5b49cb4435a6731b8b539a3a7261b32d635a6c5b320d9ad1c6cda30d729cb46d2cd6874ad6a535ca35a6d2d06c6ad358d9a365726ad1ad35831ad33635a6b46b4d0cd669acd36610
  decide +kernel

theorem part_llrlrrlllllrllrrrrlrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrlllllrllrrrrlrrl part_llrlrrlllllrllrrrrlrrr

theorem part_llrlrrlllllrllrrrrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrlllllrllrrrrlrl part_llrlrrlllllrllrrrrlrr

theorem part_llrlrrlllllrllrrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrlllllrllrrrrll part_llrlrrlllllrllrrrrlr

theorem part_llrlrrlllllrllrrrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b55a8da70d669b2d358c35a5b49cb91b346d69b4364d687386ad35a6366b42366d1b361b66c1ad6c6c1ad4da366369ad1b360d95ad361d2b5036d361b391ad65aa369b0d69b2d35a1cc1d98e365b361b66c1b620d95a6cad1ad8b366c5a1ab3695a359b2b40e4
  decide +kernel

theorem part_llrlrrlllllrllrrrrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b6368
  decide +kernel

theorem part_llrlrrlllllrllrrrrrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd58d66ad0d65b3583366c4d59ab1ab4d5a1acd62d5a6ad066cd62366b1acd61b358d9b05b3689ab4d5a3566b0d5a72b46b395a0ce71ce10d5666a6cd8d63b1b0ce366b146cd8d8db0cd9a4d66cad1b35686b2d9b066ce36c20
  decide +kernel

theorem part_llrlrrlllllrllrrrrrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3956c8d9b68d8d0d9a6cd836cd1b26c736626d8da0d999b316ae4c9b336a70d9a6b611acd99a35a4e9ab5681aad9399b16ace588dd1b1a72e98d969ab406b3663359b44d6c5b622d95ad29ad8b9435a66cd89b3663359b445ad9365b488367366c1c6cc6cda366b630d9b1b606d5b30e38db361b5ac1c365a9b4e46d34e1b4d96a35a66d3403ccd6d9836706d6c6d06d356d2366e3634371a6cd8373361b3631ad1cd9a626d8da072ce6c6c366d9b071b31b368d9ad30db3600
  decide +kernel

theorem part_llrlrrlllllrllrrrrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrlllllrllrrrrrrrl part_llrlrrlllllrllrrrrrrrr

theorem part_llrlrrlllllrllrrrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrlllllrllrrrrrrl part_llrlrrlllllrllrrrrrrr

theorem part_llrlrrlllllrllrrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrlllllrllrrrrrl part_llrlrrlllllrllrrrrrr

theorem part_llrlrrlllllrllrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrlllllrllrrrrl part_llrlrrlllllrllrrrrr

theorem part_llrlrrlllllrllrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrlllllrllrrrl part_llrlrrlllllrllrrrr

theorem part_llrlrrlllllrllrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llrlrrlllllrllrrl part_llrlrrlllllrllrrr

theorem part_llrlrrlllllrllr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrrlllllrllrl part_llrlrrlllllrllrr

theorem part_llrlrrlllllrll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l (by decide +kernel) part_llrlrrlllllrlll part_llrlrrlllllrllr

theorem part_llrlrrlllllrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x78ad5694d9b1b60e566ac6ce0decc1cb4ecd8d607961ceb3660c6d8d8b6693666cd86e19ad68d88d9b1ad1b3619b334d6235e4c6b46b4b5a41b3636c1f238ed361ad0ecd1e47663b3603b31769c3c8738356a6b64c6ad4d436703e46d1e5a2cd9a6c5a9ac6b4b48d9c35d371b06789ad38d6359a20f459ad2d91d98ae9355a86d8d8d9c369c6ce07c8f23b4d86cc0d6a9ab5474ad6a83b38e709c6b972726b46b146b3b2870
  decide +kernel

theorem part_llrlrrlllllrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrrlllllrll part_llrlrrlllllrlr

theorem part_llrlrrlllllrrll : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x765b23d90ead51ea838
  decide +kernel

theorem part_llrlrrlllllrrlrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad4b56a4d5a96cadc588
  decide +kernel

theorem part_llrlrrlllllrrlrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1aad94d5b28d4d5b26b64788e5ce1b196cd635b0d6a6b4369c74e0d689d332db1c6d3a1cb9c1b11acda6c6a6c36733360c9acd2e9c5a6b139972b4d62356c9ab64435aa74738a752e711b2ba7464d5b28d9b1cd85365b4e26cb646ad935b220
  decide +kernel

theorem part_llrlrrlllllrrlrrrll : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d6c70ecce436d8c6d6cc6d03b31d9c1e6c68f37439c03a71d3b381d3acd980d69aad51b32d9b13665b63621ad35a35a0f33985b9c73826da68d674e639d03cc1f3313acd98706ad535cd89c3a9ac0d99b1d2762e639c6c36c741b336639396c6d361ccd8e5b074874e39c35cc36a5b26ce9e50db03669b346d4d8cd5b326b990da716d38d01ccda9c8d9b16ae4d99b0c3c9b6c706cd8d68d99b1d20732b994e657328d9b1b619b370d6c26cd8d6c3367386cb618356a6ad46ad536573281ad3b1d0b7387384d6c6b4acd9b2b50d66b3606c6ab59c356a6b4c6b4d60d9acc6b58360d9d385b363a709b667361ad83b0e9b6346ce70db06cc0d956e2a6cd8b4d9ac5a1aad54d5a6ce2b500
  decide +kernel

theorem part_llrlrrlllllrrlrrrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b362b653572a6b4e71a8d69b1763a3941b36a6ad40d5aa6b4d5a86d4d6b40dce1ce0d9b1b361b1d636c6c361b635ac39b1b701d358e6369b1b361cc36c74d86cd8dc7301cb4da35b26d1d98e89b538ec744366b94ea06ad356a355a9aad4359ab46ad4d5a81d3a39c39c0
  decide +kernel

theorem part_llrlrrlllllrrlrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrlllllrrlrrrll part_llrlrrlllllrrlrrrlr

theorem part_llrlrrlllllrrlrrrrlll : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cb64d5b1cb4d878ad5a8e671ad071ab36355a9acc383738e705f0f09ab935a74355aa6ad35686ab54d5a6cad036355a9ab4d6878ad5a8da569ab5070356a6ad46cae53659b2c0
  decide +kernel

theorem part_llrlrrlllllrrlrrrrllrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0b6c4d9b1b3616c8d9a6b358738d66b066d89ad3568d9b360b710db1c5b3b09b638b67446ce70d9b0cd9b1b361367386cd866d366c20
  decide +kernel

theorem part_llrlrrlllllrrlrrrrllrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4d8da70e66c6ce0db1d0d9a71bb1d83c1b368d9d81b3634d5a9ab50d96cd8d03a674c732e61cb635cc9b43a71b1d8e360d6c76035b29b646ad66c4db4e21ad4e8da7506b4d8d693acd9a0e569ccb43669b31c9b34d6c31ad8cb5ac436675b1b41ad4d6a1b66c3acd983569ccb901d33b1c3a674c395b629ab51ada2e539c86ae714d6ca395ad629b2e500
  decide +kernel

theorem part_llrlrrlllllrrlrrrrllrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b6535a8d96e326e6436a6d19ab6535a8369b459aad46b4d9b0d39d44da56c86ce34d8d69ad0da6c76389e741cad35680e99cc74ce986ad4d68d96a6b435a6d16ad94d6a0369c6ad8d5a89ad6b41ab58d66cd83b06cb6719374e2369c6cb6355b21b566ad01ad6335ac4db172366b1b26cc3669b361a6ad365a26b62b6b11ad9a3366b1366b172078b3a71e235a66b1b62d4d68d9c680
  decide +kernel

theorem part_llrlrrlllllrrlrrrrllrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrlllllrrlrrrrllrrl part_llrlrrlllllrrlrrrrllrrr

theorem part_llrlrrlllllrrlrrrrllr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrlllllrrlrrrrllrl part_llrlrrlllllrrlrrrrllrr

theorem part_llrlrrlllllrrlrrrrll : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrlllllrrlrrrrlll part_llrlrrlllllrrlrrrrllr

theorem part_llrlrrlllllrrlrrrrlrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7c3c2d9366c6ad4d97349b0d5a9ad06c6ae4d69d8355aa72ce586ad5359ab0360f31b9c173c373826b396b1ad83635b1ad535a6b435a9b3606c0d5a9ab946ae53656ca0
  decide +kernel

theorem part_llrlrrlllllrrlrrrrlrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b366c366c2e6c6cd84d9b361b3619b36366d08d66ac6cb671361b36356866cd35a689ab4d5a36785a6ce2d0d9b1ab4e568335a6b46b4d684366c6d85b3636c26cd8d6c2d9b1ad846cd8d8cd969b1366d3686cdc19ad35a366b420
  decide +kernel

theorem part_llrlrrlllllrrlrrrrlrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6db363b0359b66cd86d80e671b26ce636c1ce33663699ab51b361b39c36c03b1b876361ec761ce1b8d81b35a8dc73350e69b360d66ce665a8e66cb50d9ad4733600
  decide +kernel

theorem part_llrlrrlllllrrlrrrrlrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd5a9aad51bc8d996b3306cd8d9ad03666cc6b2d9c6539c6cb4ccd94356c738d9b00d95ad8d68c9b2d9c646cd8b666cc7313996b368d21ad9a4db23635acc9b2d9906b62b6e1366c5b386e70ec0ec7156ce2a6cd8d98cb6536c6e196ca1ab5a363995a9b38cb6500ecd8786e4d6b3606ce34d9b1b83ab46cd8e606f0dc3a769b01ace66b346b35a6356c8733c98e9c06cd8b99b1ac6366c7336357308e6731b3986b4d68d9a35b3606b63669d3360356d26cb566b11b63636366c74b98d680d99c6ce386c9b3363730d1acd9a32d66cd186b4d8d99b318d69ad86b5886dc6c36ccd99835a5a6b4d68b6436cd86b4d86d32d66cc600
  decide +kernel

theorem part_llrlrrlllllrrlrrrrlrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrlllllrrlrrrrlrrrl part_llrlrrlllllrrlrrrrlrrrr

theorem part_llrlrrlllllrrlrrrrlrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrlllllrrlrrrrlrrl part_llrlrrlllllrrlrrrrlrrr

theorem part_llrlrrlllllrrlrrrrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrlllllrrlrrrrlrl part_llrlrrlllllrrlrrrrlrr

theorem part_llrlrrlllllrrlrrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrlllllrrlrrrrll part_llrlrrlllllrrlrrrrlr

theorem part_llrlrrlllllrrlrrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4e8da7436b1d0bb51b5a36c1b6384e719b31b3635a366c6c366c6d81d723d83a9d1da3b01ce393671d435b1b361b37036731b60f51d5a8ead43b1d80399cc5b4e68db1b09ce2e946d4d9b1b60d9d8e8f10ec6731b38d86d8e1ce8e9c3b31d00d956ca9b3636c2e784d9b1ad85cec21aad5355a9ccad940d8db36366c1d38731b34d9b0e4e61b4d8da70da6c6d360d6c743756a3ad0763b0366c73361d68eb43a701da39b1cd8363ad8db070d670e5b1b4e1ccd8d6c1b6387a8eb4760ec741b34e66c3a4dd8ec1d206cad4d56a366c6d85cec26d8db0b9d10d5a9ab51ccad94d95b281e3c0
  decide +kernel

theorem part_llrlrrlllllrrlrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrlllllrrlrrrrl part_llrlrrlllllrrlrrrrr

theorem part_llrlrrlllllrrlrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrlllllrrlrrrl part_llrlrrlllllrrlrrrr

theorem part_llrlrrlllllrrlrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrlllllrrlrrl part_llrlrrlllllrrlrrr

theorem part_llrlrrlllllrrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrrlllllrrlrl part_llrlrrlllllrrlrr

theorem part_llrlrrlllllrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrrlllllrrll part_llrlrrlllllrrlr

theorem part_llrlrrlllllrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6eb44f91ce8398da6ac6c2f638e45b363b31d09bb36383cc7b1c0e5a6cb4d9b1d81e9c3763b006b55ca8ed1d721d6c6c3ce3c406ad536c71726b6362e710da9ad35681b0f8dc391ba731c87b1ce37076370359d68e71ce0ec763807a7661c6e23b34d8e641ece383766c6c0eca76506cd2d9366cd86ce16e39a2359b1b25ad23666c5cce26ab50732ec731359ab63518ec7617548da9a9ab40e65e9ad9ac1b90e6d61b09d98ed0d8f135a6c68d68366c6e1c96cad94d56ca346ce33671c8d9b19b3636366c0d9b39720da6c379c471a8e71d3872d196cd636c35a9ad0d6c6d86b5368389b2b671b3872e9191ad3671738c39b0e5072ad6a744e71c725b2b65356ca371c40e96d49cba43a5c98
  decide +kernel

theorem part_llrlrrlllllrr : start.l.l.r.l.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrrlllllrrl part_llrlrrlllllrrr

theorem part_llrlrrlllllr : start.l.l.r.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrrlllllrl part_llrlrrlllllrr

theorem part_llrlrrlllll : start.l.l.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrllllll part_llrlrrlllllr

theorem part_llrlrrllllr : start.l.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d6e1c738c3e43cec2e87c0dd686eb035accdaf071ae30fa3d01bad680
  decide +kernel

theorem part_llrlrrllll : start.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrrlllll part_llrlrrllllr

theorem part_llrlrrlllrll : start.l.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6e8b353a751726b0e656ce6d0dc390da9b34e9b1b06b4d4d69ad1b363606d36586d9a89ad356c8da3a91d98e9b1b0ecdc3874d8d836c7386cc6cb64e5b236c5c86d8b6936731b60d96c9b2d986d8b640db347334d9a1ab4d9b1b239b1c731b3639b0da6c03b51b36366c66d8cdc41b4e68d6a74d9a035a6cb46b4d5a86d968d9ad01b2cce746d536ca1b358720f4e87469aa9d6a3a35673334d99a1d0f31aace60da5396d26cd89c9a0
  decide +kernel
