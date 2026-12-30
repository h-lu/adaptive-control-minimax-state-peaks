module

public import PeakReview.Proofs.MixM4.Part0001

/-! Mixed root 4, leaves 39305 through 58458 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrlrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cb4ec5a35a6b43969ab472d35a0d6ad58d6a0cd5a9ab51ab3561e613a5a666b4a6cd8b4cd4d6c5a66a16ab5355aa28d69ad1b31cb4d68e5a876985acd358d59ac389acd8d6966ca8b56b450e5a6b472d35a1cb4d68e5a872d35b168e5a762d0d96a6cd32d91ad2d9b105b36366c35a9ad46d4d5a826cd8b4b969b0d56974b4d43569732d361aad99b16a0b5a6b46b354d5aa11ab5334d69a9ab0d96c9b1ad926d4d8d6a6d033656b3467526acb56ab5042
  decide +kernel

theorem part_lllllrrrlrlrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cb4b669ac4d6c96b6c23a5a35ad2d91733b124d9b19aea48cd65b26b62db11d8b53a97486d9b30b6c4e676385b3988d9c5b3366886d38e56a798ad46b4d6818ea5d989b1ac6ac6d8e4b56a4e9c25d62ea4d3635a66c3674e16ce626ad68b5b447633b1c1b2d366c2d936682365c9b1cb49d916b34d548da9c5cad9a272d1cb49b4b64f382d9b19ad273369b068d7923596cccc917638e4e71ce0b553697626b43955cb43556ccb4492
  decide +kernel

theorem part_lllllrrrlrlrll : start.l.l.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lllllrrrlrlrlll part_lllllrrrlrlrllr

theorem part_lllllrrrlrlrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d35a36a6b439ac735a0b71b61b36135a6a6b4d46acd585b358d9b08da71b4b6a45d89ab54d68d5ad16b35a22e66b910dac72d1b535a1b4d68e9c85ad8d6c36c6d826b4d4d69a3566b42d66b1b3611ccda9722ec4da6c6b35a2d6a45b968839a7346cda1738dc26cd8d98b5a6c472da4e66c2e71356b471ab5a386ad4d6a35a9ad416b4d68874d334e71cc2d6966b4d84da59a6cd85ab64cd364d726b082
  decide +kernel

theorem part_lllllrrrlrlrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b658b73361372c5b5b08da5b23a5d24b5b32d1b62e46b65a371721b5a397235b26d884d69ad1b46ad496b5368d65cb49aad6908d5b45adb309acd2d7446cb646d998b6d2c49b3638d5ca466e8b64dc5b2365b26cb6436cc5c9b662e46d62e710d6a6d1ab53a56a3596b4830d6c9b6273474e496cb649b4b5935a39724d6c8c36a749b47496ab6536a3926d8b9c4e5c8d724d596ccd3689ad1ab64892
  decide +kernel

theorem part_lllllrrrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lllllrrrlrlrlrl part_lllllrrrlrlrlrr

theorem part_lllllrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrlrll part_lllllrrrlrlrlr

theorem part_lllllrrrlrlrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrllrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4e568e5a6cd8b435b1ad3996835b1acd61d35ab03369ad1cd8768e135a69ac732d34d6686b33535a69b305ab535a8e708e5c9b362d1cb9366c5a1cb4d9968e5a6ab41b38b4d9c5a39c6b45a6cd68d68b643956732b51b38cb536a6d196a05ab4d5a366c35a6b51ad356a826cd8b534d668dc6c5b36269e2d360e7169a6b346cd8b5339969b02d56a9ab546ad6356a10
  decide +kernel

theorem part_lllllrrrlrlrrllrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d2e4d9b16ce236c5c9b370b66c4365a6cd8b51b2e4d9b16a0d69ad1acd6359ac0cd5a9ab51ab5356a1b39ad04e65a69a6d362d4d351ab4d35366c5a69a85b2d64d96b23c2371726cd8b66c46cb9366c5b3621b2e4d9b16a365c9b362d41ad368d69cb46acec56a066ad4d66a356a6ad436b4da831ad35a2d9b134d4d6cd85d899a8d9b16ce269b31b370b66c4d53c6682d696b49aad51da10
  decide +kernel

theorem part_lllllrrrlrlrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrlrrllrl part_lllllrrrlrlrrllrr

theorem part_lllllrrrlrlrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrlrrlll part_lllllrrrlrlrrllr

theorem part_lllllrrrlrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrlrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b5725ac8eb50eb44d732d4e65cc8d5a9ad033a71ce1cc9d8eb0ec7606372e4cd1758e39236ccc5d38d24d96a6b46ad49ab3568d56a9ab506cc6cd8d69366c6b4d6836686ad4e35693359b1ad2706cd8ccb669a66236cda39c1b66174ec39d839c73826da6b47236cc2eb1d61d8c738e7046d9a362e71cc6e36136a5ccc86cd6365ab436c6b683366c6ad686d35a1a355a6b51b2b54d5a8738da6b5066b4d5a35a6b4366c6b35a0d0d9b1c6738c66b636336718c6b4e34e2d69b1b1980d399cc6a6cda39c19ad26d3b0d36474e8d2d4e99a1b32cd5626e370d9b0b4ec7168e9d1ce1ce8e705ccd2758ec34d4366c6cd85a7332d1ccd2d3665a04
  decide +kernel

theorem part_lllllrrrlrlrrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b33668d99a336c6e139968d9acd85d89cb0e99cc6a66cda39c31aad46d4ced135a0d665b389b1b32e53561b34b3665a0b66c5b3626c6b4d86e370b66c4d8ec5a6c1b38b94d8d66c366c5b3626c732d3604
  decide +kernel

theorem part_lllllrrrlrlrrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd6c3666acd5a0d9b60cdb1c7366c3b0639c6c6ce3586cd8e619b4d6b0db430d59b2b9935686d996a1b6266b3635a6b1b2d35a1b36365a826d8ec39c399335b31ad9a1b536c10d99726d2b6646ae6c62d9c690d6c6b3586d685d6c3c26cd8d9b0d6c6b434d69b361cd6846b4d68d68d6934d66c6b4d86ad9355aa1a366c6c6b49a9b36366c3569ad0d06ab39572a37165b34cc835399e316c9b6370b6711b34d69ab61b4d682db8e1369b5873a1738dc21ad395a8db68c5b9273a362dc71078acdac745a356a6cd872d6919ce89ad366c356a8cd9d10d6ac7a32b535ac7465ca818
  decide +kernel

theorem part_lllllrrrlrlrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrlrrlrl part_lllllrrrlrlrrlrrlrr

theorem part_lllllrrrlrlrrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrlrrlrrll part_lllllrrrlrlrrlrrlr

theorem part_lllllrrrlrlrrlrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ccd935a6c6c336b343666a6cd8d9b067683ac5758a356c96adb1b42753ac1cb3ac50d966b1cc99b2cd9635b26b6431b2d34b5a9ad11acd39b0da7606b36369335693669b0354d99a9b36366c1786ad3666cd0b1d2b946ad9b1b30ba35b34d9858ec57286b358da6d42d69b384da6d173239b1e1d8c366c6d63a85ace9d09ad35a8b5a6d11b4d68eb0db1c04
  decide +kernel

theorem part_lllllrrrlrlrrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd35a3666cd635b02d99ada6c1366c6cd86d636d05acd9b08d69ac75a6c16ccec26cd8d6371b0b669b1b310d9b1ad35a35a6b43969ad1cb4e5a05b69b46cd826d9b0dacd836cd86d66c0bac75a1d3b411b34d66b1b361cb4e5a359ad02db4da366c136b361b5a1d5a6c3ad3581768f0ed1da083b19d8e1b3b186cd9b1ad60cee139b34d9a19d88dad8da15d29ad9b1b360aead85034
  decide +kernel

theorem part_lllllrrrlrlrrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4cd9cc35a66b4355a9ad1ad35a1b2d37473a0335a6b46b4e1ad335986ccd66b1b3606366c6cd86ae35c3668d96c6b066cd8d9b0d6973346b66830d66c6ad899b336366a3b36360c6cd33564cd9a6b1ad8d860d699ad92db3613699b5a21ae5d21b6696cd2266cd8d63b385d26d8b91d2d3a97486e8b64d96c8d9c5b3620c6b4d68db0e9c3a71335acd86b59b06b5a6c36b2d411aab5a6b46c72e48b56b361e1d6890d6cd6361e9c1ad368d66b1b0d6cd8d6c06cf27981b36335936359acd8d59ac18d66c9b1b3669acd83435b256b64b0358
  decide +kernel

theorem part_lllllrrrlrlrrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrlrrrlrl part_lllllrrrlrlrrlrrrlrr

theorem part_lllllrrrlrlrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrlrrrll part_lllllrrrlrlrrlrrrlr

theorem part_lllllrrrlrlrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3366366c6cd8398ec3666cc6ccd9a198eb46768c3666cc6cd8d66c1b347686ccd98d9b1b360cf0758ceb18366c6cd86cd399b069b36366c31ad368b991ad361acd8d69b0e71b1b30d98d66b1b4d6a18d5b26b45ad3688d6a6c6d86d8f00d69ac365b31ab66199ad368a72b46ccd98d99b3433356b1ad6163a56a1b362d9b1363668d69cd866d3626ad1acd04
  decide +kernel

theorem part_lllllrrrlrlrrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d68d9b1b361b34d9b033666cd8d6c1359ac6b4d6b066b4d9b08d9b1ad1ad8d68d66c6b35819b33666d35a09acd635ac6d60b5a6cda10d9b1ad366c39ad05b69c26d36a366d0b5b1b11b36359b1ad3586b36359ac0b6d368e6c136b1b6686d636cc16cda39c20db19b638763366d1e06f0b4ed168d9ad35a19e26d5ac34f10364
  decide +kernel

theorem part_lllllrrrlrlrrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8
  decide +kernel

theorem part_lllllrrrlrlrrlrrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a8d9b0d6b1b1cd8369c6b363566ac1d6c6d06b4d68d9b1ad35a0d9ad36680d6b1ad8d9b069ce6b426cd9b1b360d3ad447334e668d66c6b4d836369b36366c1a369b36366c1cc9b59b34340
  decide +kernel

theorem part_lllllrrrlrlrrlrrrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x732d4d8d9c5b26cb436696a6c6b5363366c4e6c5c8366c6b3586b4e36717389ce2d033599acc6b3586b358d5a6b4366c6b4d606366c6b86d3635c1b38d6366c6b819ad98d96cd0d6b1ad9a0c3665a6b46b3668d68cd69b1369b19b621ab4d68d9a6b1ad866b4d6cd09acd8cdb4606b4cda6c66cd89b34b9c43569acd366c33666ce1819accd58d9b0d9b17272d1b4d8b6c4db1686cb4d68de16c9b2d031b4da35c35a6b46b8369b46b86b64d8335b361ad66c1ad9b0d6b36060
  decide +kernel

theorem part_lllllrrrlrlrrlrrrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8b66c4d68d66c367385b3626b46cd8d6c36c760366c5b389b1d8ce4d686e362d9b135a3b19cc72d03663665a6c6ccb4d686b4d8d69c1b36366c359b1ad35818d69b1ab4da1b36358d9b1ac1b31b2cd968d96cd1b2d9a0c367316cd89ad1d8ec36c7606cd8b66c4d68ec74763a0738d8b66935a3ac6749ccd0d9b16ca6b4758ce9399a06a6ab4d68d5a6b435a66b4c3b19d8e1b361cb4d63969ad031ab539a359a9b0d66c6b46bb0d70d9a0d365a6acd86cb668d96cd060
  decide +kernel

theorem part_lllllrrrlrlrrlrrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrrrrrrl part_lllllrrrlrlrrlrrrrrrrrr

theorem part_lllllrrrlrlrrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrrrrrl part_lllllrrrlrlrrlrrrrrrrr

theorem part_lllllrrrlrlrrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrrrrl part_lllllrrrlrlrrlrrrrrrr

theorem part_lllllrrrlrlrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrrrl part_lllllrrrlrlrrlrrrrrr

theorem part_lllllrrrlrlrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrrl part_lllllrrrlrlrrlrrrrr

theorem part_lllllrrrlrlrrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrl part_lllllrrrlrlrrlrrrr

theorem part_lllllrrrlrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrlrrl part_lllllrrrlrlrrlrrr

theorem part_lllllrrrlrlrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrlrl part_lllllrrrlrlrrlrr

theorem part_lllllrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrlrrll part_lllllrrrlrlrrlr

theorem part_lllllrrrlrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4d66b436c2d6c6c4d66a6b4d61b5356a16cd8db08e6d46d169ab36715a8d59ad8ad436ac5ab665a22e746d10d66b472ce5a1ab5a359ad05b370d9b09ad35a35a6b4359a9ad350b66b1b3611ad58d6ac3a96d48b713569d8ad46ad3a56a1ab66c5a2d69b362d116d368d7220d9c5ca6da362d9c472b3a5b58e87a45d286cda8dc2db1b13569ab473616cd8da235d4c6d85a9ab568d6a35732d1ad436b4746ad68d5ac0b5c9ad102
  decide +kernel

theorem part_lllllrrrlrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d4d72d0d8ba9b55a86c4e6d1b16e8e23c97278dad8370b5e8e11b64b6cc4dacd5a875a87896b6b1cae5a1cea086ad5a35d21cacea6ad68745ea28ea75197a8e26acb95ca4f156ccca394d356b278ad2d9c5a91d2da91835b1b5419acf25a3a5a6dc70b6436a6ae5a0d6ac72ace9ad61e865e2a1cd6ab030d7626b91a6e4e9d88dd05ad65a35ab0d3a9ab6586e09b3a56cc2eb51c72738e613a5ca8d6a936c5b4e26d62e9c472e7139720ecc9d19c74ea38c66cd8b59b135ac8d6c9358d96cc9b2e991ab64d721e0d1b334b56a6c7291ab999926cd2ea6d473a866b139c6996b54d5aa3a9639c6c2355ce8ccd26cb959030
  decide +kernel

theorem part_lllllrrrlrlrrrrrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x72d69ad1b4d682db8d84d9b1ad3635a9ad05b66c2356ce35a6b416d6c26ccd9ad360b6d8436cd8e705b989b6a6d46cd82db3846d9b1b30b6cc4db535a8d9c16d9b08359d62d1ace5a1b5a9b42e4da746acd5a8d59ab06769d08ed3856a73359ab1ad82bce140c
  decide +kernel

theorem part_lllllrrrlrlrrrrrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1acd8d98d66b46cd86b4b935a5b62365b20cd9b1b1b358d9b0d69ad1acd6818d699b3586b3366c1acec9749d92ecc4356cb6419b3635a366c6b61ad3a5a35a6b40c3656cd8cd6916cd35a6c6b358d9b026cd8d3b12d69b1b2d9b1ad043572e4e5c8e5c8e5c916ae5a72d1cb4e5a1ab968d5cc826b6696cd89b34b66c43aad643aad512d9a72d39723969cb43969cb91ccb9c411b65b26c722d6cb64d68d6910d74ac761ada367315b4a35cae50738da7606b6335a4ce66b58d6ac139c74ec1b1cba626c6b635b0e5a74b46ad4d5a830da574b6a4a0d8
  decide +kernel

theorem part_lllllrrrlrlrrrrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrlrrrrrrlll part_lllllrrrlrlrrrrrrllr

theorem part_lllllrrrlrlrrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6ccd9ad1acd686d4d7483356d8d6c39d08d69a6b4e5a35a6b4397272e46cb6416ccd9ac6cd86ad4d5ac08d5b363635a45ab5b1ad86d3611ab66c6c6b48b5b3635a35a9ad0436c96e51b72d1b468b7363611ae54dad3310ba56a6d6c70ae946b4d686ab536ad471c95d38e750a356b928635b8e26b46e6c6c2da46b66c6c4d6a36cd8dc16d98874e36cc5c8d6cc9d1b662e416acd5a8d59ab4356733c2b51cad4d73856a08
  decide +kernel

theorem part_lllllrrrlrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrrrrrll part_lllllrrrlrlrrrrrrlr

theorem part_lllllrrrlrlrrrrrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ba6d1b82db313671ad4d6a369b505b66c235ad35a366d05b66c26cd8d69ad86b5356a0b6e3610f25c9b9b1e0b691b9b1b0b6936d368e6c16d98835a7742d1acf385a1ab39b47a168e66e85a6b635a356b46acd5a0cd6e840c
  decide +kernel

theorem part_lllllrrrlrlrrrrrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_lllllrrrlrlrrrrrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x733a7982f135a6c6cd8ec66d8ec066ba6b608d66b62da51b5a1b4ad93b19d8ec1733b1c28d66b4b6940e6d61b6c19cc9b36359b30d6c6b396834e9ad8735b0686b5b1c3674c359b2d1ab9c60d3a747635ad0635a6c6d1b61acd8d8d9b06b63b0d5b1d81b634f1373469e8c35c9e61d1b4eb0e81b1ccec6367630d672d1e2d3b4668340
  decide +kernel

theorem part_lllllrrrlrlrrrrrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cba9abd25c86ea0b5ba8e13672b4e65ca1b39da1b85b8e273b0dd0b71b106d6c372b4e7172819b3635ac72d396874d6b0239b1a74b9373398db05d988dac5c9b59c8bb610dd2e46ae9c419b38d72d1cb4e5a1d372d026ced1d875a3ad05cce709d63b0eb1d9a0b9c73a10d9cced1c2d9ce13a675b0e16cec7820d73c362dc713a761b16e37086e56cc5e334e71a20cd69b1cb93b172397278b90e5a72d1cb4e5c810
  decide +kernel

theorem part_lllllrrrlrlrrrrrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d4d5a8e70d5a6cd362d711ad8b9359b985b621ab968e5c9bb42dc40ce6c6c6b5a359ad0ea6ae5a0635a71b335b1ad82db84d69ad366866b6886b4ceb6361749b66c730bb3106b4cd9b16ce26d362d9b10d666d9b0dc2db1b135b361ad85b5a362066cd8d9b0e5a6e2d1ad3a5a1ad365a3969b2d030d5a9ad1b361d8b4eb45c8e5a74b4371726e8b646cd8b6c4da6c5b362066cd8d8d66b46b35872d3968d69cb40c6b4ce969d62e90d699ad35a0d666b635a362e71b1366c6cd86cc5b4d8d886acd96d6c16b709b336cd82d6d840cd9b1b361ad35a359ac36c5a6cd8b91d2d36c5a060
  decide +kernel

theorem part_lllllrrrlrlrrrrrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrrrrlrrrl part_lllllrrrlrlrrrrrrrlrrrr

theorem part_lllllrrrlrlrrrrrrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrrrrrrlrrl part_lllllrrrlrlrrrrrrrlrrr

theorem part_lllllrrrlrlrrrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrrrrrrlrl part_lllllrrrlrlrrrrrrrlrr

theorem part_lllllrrrlrlrrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrrrrrrll part_lllllrrrlrlrrrrrrrlr

theorem part_lllllrrrlrlrrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x792e8e5cdcb43705b71c239736b0dc16b71c473636359cb472d36c5a1b58d5cb902d99b58d5ac39b504359e4b91d2e8d6ea316d9882d67370b46b4e674dab067886bc55a8d569d36b0dc2b71c504d9d2d1b94e8db385b21b58d9cb416d635cb43a6d5608
  decide +kernel

theorem part_lllllrrrlrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrrrrl part_lllllrrrlrlrrrrrrrr

theorem part_lllllrrrlrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrrrl part_lllllrrrlrlrrrrrrr

theorem part_lllllrrrlrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrrl part_lllllrrrlrlrrrrrr

theorem part_lllllrrrlrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrl part_lllllrrrlrlrrrrr

theorem part_lllllrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrrl part_lllllrrrlrlrrrr

theorem part_lllllrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrl part_lllllrrrlrlrrr

theorem part_lllllrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrlrl part_lllllrrrlrlrr

theorem part_lllllrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrll part_lllllrrrlrlr

theorem part_lllllrrrlrrlllll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b34e68d66cc6ccd0d9b0d9ad1b0d69ad61b361acd359a359a6b3606d8d9b06d8d8da6b43703666b1b331b346cce63668d99b1ac35a6b06b3536359a6b1b035ac6cc56a6b3668d9b0ad69b146b2b6694d56a8359ab46b535a135acc71cce3631b4b546b48dc71b361d3a1ccda8cc73363668d6c6ad0d69b1acd1b361b06d2b5695a356b2b41acce569a272cd35699a6a3566a6acd0ea435a69ac6cd36359a1b334d669b06b346ad535a8d1ab535a349b3634d666b0e3a98d566b1a46ad4e33658d53566699acb1aa82
  decide +kernel

theorem part_lllllrrrlrrllllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x758ed4c34d9b1b31acc35a6ad3586d56a6ad07383ad2d99b31b40db2635ac6e15aa6aad6c6b851aab556ca1356b4d8d8e5c9871b58ec3b0eb1c31b52d51b52e548d5ab5386a66ad59a354c6acd661ab4ad65366ab42355ad5a385accd35ac3a8d4da5a36964d5ac66c6d320
  decide +kernel

theorem part_lllllrrrlrrllllrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b64dd39833a9356a6b4d46b64761374d86e7067668eb426ad99a356b435a6b46d368366d361b9c0db0dab46b4d3586b668740d6a6b1b49ad35a366b41b334dc6c1aad8d1acd35a399a351acd98d4d26b34d9b0e9d835a635a6b1a46cd8d9b0d98d9b1c34d69b1ad61b3636c1b8d386b0d99b346c7331a6b3359a3a3436669a7368ed0e46cd6335353569ac680
  decide +kernel
