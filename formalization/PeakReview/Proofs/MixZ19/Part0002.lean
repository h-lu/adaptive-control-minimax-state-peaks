module

public import PeakReview.Proofs.MixZ19.Part0001

/-! Mixed root zero, proposed leaf ranks 17459859 through 17482329. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrllllrrrlrllrl : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad6cd86cd8356b66c399b03d98d987b31b30359c6cd86ccd8cd9a706b3535996cd21b58da36666b35b0399accd66d00ecd8d1b34d9c6ce0766c6c35a6ccd9c07666399ad9b0db03a66cdb46d8035b1ad361b366c1b36366c4d9b1b3621b4d66c39b360d6c6d26b635b106cd9b0db360d9c6ce31b336660d9b361b66c1b36366c4d9b1b3206cb4d968d966cb4365a6cb472b658371b1b6361acd359a1b34dc6c3569b2d0366cd81ce39c3635c6b4d686d9b039c7386c6d359ad0db360366c66cd9b0dce06cd8d3666cd86b66c0366c6cd86cd8d9b06cd8d9b0d9b1b36066cd8d9b0d9b1b360d9b1b46cd8d9b031b36366c366c6cc366c6cd86cd8d9b0368d9b1b31b36366c1b36366c366c6cd81b00
  decide +kernel

theorem part_lllrrrllllrrrlrllrr : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ab6cd86cd8356b66c366c0d6d98d86db31b30359b361b3661b33633669b606b36c366b0d99b19acd3681b366c35b0d99c6b39c0d9b346b61b338d66cd803b331b335b1b81b66c636c6c6cdb0dc075399b63a0ec9ccdb361b600d9b361b6706cd8d9366c86ce35a6c35b360d9b1b389b38d9c41b366c3b360d9c6cd89b36435b361b66c1ad3698d9b881b336359b0d969b2d0d99a6ce361b2d365a0d9c6ce1acb4d9686d8d8db1b43666c6ccd035a6b635b01b38cec70e71b1a6b66c3b0366979c386cccdb361d80d9b1b361b36361b8d8d9b066cd8d9b0d9b1b38366c738738e7031b36366c366c6c366c6d86e370368d9b1b31b36361b36366c366c73606d00
  decide +kernel

theorem part_lllrrrllllrrrlrllr : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lllrrrllllrrrlrllrl part_lllrrrllllrrrlrllrr

theorem part_lllrrrllllrrrlrll : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllrrrllllrrrlrlll part_lllrrrllllrrrlrllr

theorem part_lllrrrllllrrrlrlr : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccd8e9c34d9b1a39c73869b36343b31d1e638766c3b0ecd87607666cc3b33660ecd8d98766c6cd806b34d9b1a6ccd0d76346bb1b01ad35a397272e4366c74da074e39c3b31c76383b339875a1d9b1b383b38d80d66ccd3961ae9a37340d69ad1cb939721b36369b00eb3631b3627b274766c6c3b30764e8ecd8d8766074e8ecd8d6c1d983a74766c6d0ecc06ba70d7383a7474e80e6731cce61d4ea3ac7581d368e5cc0766c6366c63d93a3b36361d9835747698ec0e9d1d9b1b0ecc1ae8ecd8d8766035ce1b9c1d3a3a74074ce98e674c3ac7661d63ccc0da6d1cce98035a6b19c6cd8b6d06ce2d366c5b20
  decide +kernel

theorem part_lllrrrllllrrrlrl : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllrrrllllrrrlrll part_lllrrrllllrrrlrlr

theorem part_lllrrrllllrrrlrr : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d2dec8ba4d68ecc746ad36cd8366cd81d98e35a6d9b06ce71ce01add9b0766c0d7b360f38d801fb361cc1f71b83b301f433e8700f9725b34d656cd8d9a6b60e71ce035a6ab66c6b4d9873c39c03db361ce3981ee71b839c6c01f9c7383b303f38e741da603e8c7b2600fe1e87d83d06ba41e91fb30d1ec9c1cb43ad20
  decide +kernel

theorem part_lllrrrllllrrrlr : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllrrrllllrrrlrl part_lllrrrllllrrrlrr

theorem part_lllrrrllllrrrl : start.l.l.l.r.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lllrrrllllrrrll part_lllrrrllllrrrlr

theorem part_lllrrrllllrrrr : start.l.l.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ea5f1c6db0f0733d8781af47835e3c03ecc3ec6836674075f61e0f383e387980fc7a1e3873340799cc6c35a63d64750399d86b469eb4c318
  decide +kernel

theorem part_lllrrrllllrrr : start.l.l.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lllrrrllllrrrl part_lllrrrllllrrrr

theorem part_lllrrrllllrr : start.l.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lllrrrllllrrl part_lllrrrllllrrr

theorem part_lllrrrllllr : start.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lllrrrllllrl part_lllrrrllllrr

theorem part_lllrrrllll : start.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lllrrrlllll part_lllrrrllllr

theorem part_lllrrrlllrlll : start.l.l.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1dc6ad63871cd88d35a9c7334e71cc36c1d31aca6d68b6b613636696cd246b0
  decide +kernel

theorem part_lllrrrlllrllrl : start.l.l.l.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3634ce731b1b368d86b60d6696b36369c6c30d66c399a66b34c6b4399a6c74e3589ac66b36395a933134ec6b4d86e706cd8d6a39d306b35a1b6356a6c36cd8366c6b358735a60d99b1ad06d334e71a35a6b47334335a6726b5363646b4d68d99b21b06cd8798e399c35b0ed3879b0738f306ccd8399b1b4e1b1d8e636c3669b34360d672c1ad35a36c8ecc74798ec1cb8e5c1b8d8d96c0d9ad0d9ac6d91d8ec39e0ecc71d8e0e66c6b3581ad35c8374369b1ad1d2cf16356a39c5a6e2c1a6b4d8d968f1672c6ad472ce5a395ca0d86c3671b3626ce366c6cd8706ccd69a86b3356a4d69b1ad363972639a835b06b41b0
  decide +kernel

theorem part_lllrrrlllrllrr : start.l.l.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ad635b3583671a69e38de0db46e0d9a1ae90d56d0d9b38e6c4d5a44d59a8d66cad1b358d9c6cd81ce39c39da0d9b361b360d9b0d9ce1d3b06cd9b0e706cd8396cd81cacec568d6c6cd874ba41ace39c66c738d9c31ccd8d989ccdc3639c761ce0d99b1ad3843c6d3635a6b4072ce53966c0
  decide +kernel

theorem part_lllrrrlllrllr : start.l.l.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lllrrrlllrllrl part_lllrrrlllrllrr

theorem part_lllrrrlllrll : start.l.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lllrrrlllrlll part_lllrrrlllrllr

theorem part_lllrrrlllrlrl : start.l.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2cce745c9a367466b496b4d696b48dc35c6b4b67311b908dc5b89ad1ad49d5a8eb4d60dc6b5ad033b1cdb0635aa6b358e5d1ad06770872b356a4b56d29d26d1ad2b59b314e5b624e56a10
  decide +kernel

theorem part_lllrrrlllrlrrl : start.l.l.l.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b362d69b38d86396cd88d96b689ad90d9b16d38e6371b0c6cb66b11ad366c335ad10dc9726d2d72d135c8dd1720b726d1ba363721c6ce5b274366b64e0e9d473c86d6a790366c1ad399a2d99b31b3636846ad66b0cd9c5ad38d8d69b46e81ad0d6c716d3635cb0c1cb935a3746c35a6b474d68370e6731cce61d3a3a741ad399cc35a6b906cd83699cc6d38da705ad35a371b0d69b46b4d6830e71b63871e9b43c366e87835a1ad399b0cda6d1b8d8d9c86c074b6b138e5d26359b363985b3398d9b1b3609b62db2d11ad62d6738c4e5b5881b0
  decide +kernel

theorem part_lllrrrlllrlrrr : start.l.l.l.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccb9c71b263667319b3638e6c70c397274bad10da99ad6998c6d236731733b189b4b672d11ae935b4873398bb19d8c68d66cc5b38d8d9b1b830d96d688356b0d9b8786c9ac6e39d0ee0e718db1a1ba3743b0d9ba1b360da3a7474e87a6b41b8e9d0d9ba06cd81d33ca68ecd86774673a360d681b5a36335366b46e86cc6cc3959b8cb41cce98d399d31ad83969b363985b38d8d9b1ad8390d69749ad8b678c43b1c6d8e1b49b638db1c359ad06cd8d9b0dc6d86cd8369366d86cd8738d9b0d9b81b36621ad335a6b43666e316d8e36c70e901cad4e65ca0
  decide +kernel

theorem part_lllrrrlllrlrr : start.l.l.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lllrrrlllrlrrl part_lllrrrlllrlrrr

theorem part_lllrrrlllrlr : start.l.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lllrrrlllrlrl part_lllrrrlllrlrr

theorem part_lllrrrlllrl : start.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lllrrrlllrll part_lllrrrlllrlr

theorem part_lllrrrlllrrll : start.l.l.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f3853ab465ad363c6727c38ec61b34d9a359a6a6ccd9366680f53966b340ea6b6b6410
  decide +kernel

theorem part_lllrrrlllrrlrllll : start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ba3d837b06f079c0ec761b39839d86ec1ce364e71b2375b1b06ecd81d8f13c788733a766c0f279c1d3b081b8e8d9ac6cd91bb0f839d86f03766c1bb0770ec4f1e200ecce474e351e334e71a8d9b19b1b3a7226d9358d7663cc1e70f383a5c8736600
  decide +kernel

theorem part_lllrrrlllrrlrlllr : start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d334b9c6b358d8736c1d3a35a6b439c7035ce35a68e9d8399ce86b9c0369d986cd68d8738d9ad1b0733a70e71b4e81b33666c359b30d9b46ad60d9b1ad1b358d6b0366c6cd86cd8d9b01e63a35a9d0e7661ad35a360dcc6ba740e6731cce61acd61b58db30d69ad81b36359b1acd606b635b0d6c6b600d766c6b61b6381ed87ce078ec0738d9b0f360d98e6d1ae61c8e71b8dc1d9c1b361b3666ccc399cc3590e71cc6ce4da36726c1ce39c366b46d86cd8e6c00
  decide +kernel

theorem part_lllrrrlllrrlrlll : start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lllrrrlllrrlrllll part_lllrrrlllrrlrlllr

theorem part_lllrrrlllrrlrllr : start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7ae630da4f38e31d642
  decide +kernel

theorem part_lllrrrlllrrlrll : start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lllrrrlllrrlrlll part_lllrrrlllrrlrllr

theorem part_lllrrrlllrrlrlr : start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d6b9c3c31dcc6e70703f198336e1c66e38d8da479c39c34e6b61b61b3706e36c63606cda36c3670dc4e71a69cd8ce4369b46cd8d86cd6c36c1ce39c39b306b58da35a6d0db1b46b4366c7361b363601abb38d0e66ce1b1a6d331ccd369c7206d9b1c6dc23c71c9b636635a39d1d39108
  decide +kernel

theorem part_lllrrrlllrrlrl : start.l.l.l.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_lllrrrlllrrlrll part_lllrrrlllrrlrlr

theorem part_lllrrrlllrrlrr : start.l.l.l.r.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7770e3479c3c343a8cea9a9d44
  decide +kernel

theorem part_lllrrrlllrrlr : start.l.l.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lllrrrlllrrlrl part_lllrrrlllrrlrr

theorem part_lllrrrlllrrl : start.l.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lllrrrlllrrll part_lllrrrlllrrlr

theorem part_lllrrrlllrrrllllll : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x766c6cd33669b03ad3599b3303ad1c3c7a1c723b363669b31b34d981d69b334d99a075a3b0763ad0ee83643a66a6d8e36c61cdb0dc3761e06cd8d6c367386e0d9c5cc9b36336435b1b61b39c36c1b4d8cd9b135b1ad19b36300eb4e1c6756a6d0e8d1cae991ccd399cc399a733986ad4da66d300
  decide +kernel

theorem part_lllrrrlllrrrlllllrl : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x79c339394f386731d8cc369cce639721b366b41d5ac6cb6983b660738e706ad6369a6d361ccda6c0d69b35cc0eb358d6c66cd8da0766b366036c71e380d69ad1b33661b398da8d9cc6b4d9680
  decide +kernel

theorem part_lllrrrlllrrrlllllrr : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x79c6cd8d9a3669b340eb38d5c0eb361d83cd687878c3ccd96cd1ad9b01dc781e70ec1d9ab590ee83b460d5ac6cd8d8d9b1b360d9b19b36306b535a66b6361b4b5b181d9b1b1b3636686cd8cd66c6c0eccd3666a35b19b36301ce93a3b4e1d06b358d66c6cd86b36366c1b358da359ad1b360359ac6cd8d6c366c6cd835b1c6b636c03b363668d9b1b3435a6c6cd86b4d8d9b01d99a9b33661b36368d9b1b3600d9cb693a1b35a70756a6b90eb4da00e674e1acdc61cd8d8e9b61ce06ccd9b1b60d5a732e50e66d8da1ab536716cc80
  decide +kernel

theorem part_lllrrrlllrrrlllllr : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lllrrrlllrrrlllllrl part_lllrrrlllrrrlllllrr

theorem part_lllrrrlllrrrlllll : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lllrrrlllrrrllllll part_lllrrrlllrrrlllllr

theorem part_lllrrrlllrrrllllr : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7d34798635357b3607ccd81ed0f607a3c3d1e0763b0d8e7863b1d86c73b0c36c6cd87368e6d80e71b1ccc738d8e661cda371b80d69d8d98d9b361b366c06ce9a9b35b0d6b60079c63a3b31d0d68e719b27333646cd8d8d9b3586d9b01b335365b2366c69cdb0db601b355acd69b0db3603ab5b361b66c003c7178a6ccd63666cc35b8dc0e746d8366b66d1b6c07c07569ab46b71e074e8e7075b5b0ed03d68e80355aeb5cc36e6076d86ec07c743d01fb347641f661d074e81f6b41c727ab0f0e40
  decide +kernel

theorem part_lllrrrlllrrrllll : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lllrrrlllrrrlllll part_lllrrrlllrrrllllr

theorem part_lllrrrlllrrrlllr : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7d8eb071e23eb1c3cc3a740f1e1b2d4d96c8db1b681d4f076d98274e3a743b3471d9b0ec0e71d6383a7139c6d3686c6cda21e8ea35a6b46d6c3b603675a3c0f6cd0f41ea6cc0e9d1d3a1e66c3b0ecce61d9a07663a3b31d6074e3a70e71b81b8f0da6e0e71b4d836c761b34d9b3606d8d9ad800f31789e8ce4e7873a1e1a6cd8cdc40e9e63335d68d9ad60db43c413acd6356cc1da1d62738d1d9c6b4cd9b1b40ecd9cc0eb3568790ee1c7886cd6c9b436a3ab44d68d69ad335b18d6c86d396cc6b906d699b363872d6983ad8e36c60738e9c06cd35a36731b3660d9a71b359b0dad01d8b4e535b3391d1d689ad0d9ad3076638bb363687661d23573343999b3346d8e364d5a6a08
  decide +kernel

theorem part_lllrrrlllrrrlll : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllrrrlllrrrllll part_lllrrrlllrrrlllr

theorem part_lllrrrlllrrrllr : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d9b56b436d8cec60751ea23dd8cec60eec67301ea707b31d43c0
  decide +kernel

theorem part_lllrrrlllrrrll : start.l.l.l.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.l.l (by decide +kernel) part_lllrrrlllrrrlll part_lllrrrlllrrrllr

theorem part_lllrrrlllrrrlr : start.l.l.l.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d68
  decide +kernel

theorem part_lllrrrlllrrrl : start.l.l.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lllrrrlllrrrll part_lllrrrlllrrrlr

theorem part_lllrrrlllrrrrllllll : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x733b61da0d78f03e1e1f0f03746d19b8d8d9b0dc6cd86cd80f663a1e8e873346b4d8b9c6cda1b36c1ce366c366cd803ac75a1b36359b0763b38359b1acd81d8ec3b1d83b1d8763b01d3a8dd0e746e0e746e1d3a3701d38da6d0d9c731b368d9b01d6c3ad8359b1acd83b3475b06b358d66cd80ec78763b60763c3b1d80ec75874ec1d3b0e9d9072e6399e383a7474e80e9c74da1acd8d9c359ad1acda00
  decide +kernel

theorem part_lllrrrlllrrrrlllllr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d38f1ec0e9c76c3b6035e3b06f1e035a6b46e4dc86c9b8db0d9b0d9b86cd839c6cda1b38e700d766c3b06bb31d07c3c3c706d368e9b434dcc761b4da1b58e8d69ad075a3a39a6d0e9c6cd8035b1adc1acd8d99b06d8db0d9b1b33606ce70d69acd83b1d86d8d6c073398d6cc3a761ce8366cc6b586b98d681b4da369b4366b46cd8738d68d9ad01adb0d6d836666d86ccd35b036d86db06ccd8d99b6039b361b3366c1acd9c356ce076c3b60db86db00f1a76361b3366c1d63b30e9d981b3336663666ccc3666b31b3366c6c03a6d1d3686b35a359ad0d71ad1ae35a00
  decide +kernel

theorem part_lllrrrlllrrrrlllll : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lllrrrlllrrrrllllll part_lllrrrlllrrrrlllllr

theorem part_lllrrrlllrrrrllllrl : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b66c36cd8366c6cc71b33663836d1d86ccd6336c66a60ecc746ce35b81d38d71b80e6731b2d986b4d6c1cce6399ce0da72e606ccd8d9b1b3603d87661b6334d9b0d69b36078ea3569ad86b35b01e336cd8766c0e66d9b0ecd01ce39c39c74e0d9cc7339c0d6c738e706e63730366c6ce1ce370d9b00d9b1b1a6cd8e6361b4ccd9b1c686cd8ccd9b1b18e59ad8cc1cb363967383999b1b334d8359b1ad361b334d9c66c06d638da70e6b46d46d6381b398d6b06cd8d98d8d9b1b31b8366c6b1b1b363670d8366c6cc6c6cd8d98e1b3638cd9b1b361a0d66cd86b4d9ae06ccd3670d99a6cd81ace70d66d8366c69b1b38d8e6035a6b46ad61acd636a1ae4d6cc35a6b90d69ae46ad680d9ce1b36680
  decide +kernel

theorem part_lllrrrlllrrrrllllrrl : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3634e70d9b1b1b360e666c6cd8d8d8366c6c6c6cd8d8e61b38cd366c6c6c0d99b1b33686ccd8d69a6c1b33670d99b360d99b1cccd6035a6b91b51ab5a36874ec39ad0e9ae46d603674e1acd99cc0d9b1b1b361b3636635cc1b3636358d9b1b346b41b36398d9c366c6cc736c0d9b1b31cc6cd8d98e701b336c3666d8366c6c6c6cd8d8db0359b361ad35cc1b34d358d9a6c6d01ad98d6ce0d69ad0d726b661acd683b31ad986b4d721ad98d6cc35a6b40733a70d69acd8d980
  decide +kernel

theorem part_lllrrrlllrrrrllllrrr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b366c36cd8366c6c6e1b38d8db40d6cd86d9b06cd8e638d9b1cc780ecc761acdb0d66d81d98ec359b61b36b803a71d3876336c7074e3a70d99b8c1cce6399cc399cc7339c06cd8d9b0d9b1b61b3603761d9b06ccd8e67383669ce3606ec3b360d99b1b3986cb4e66c078e8d9b361b6683c71b9c6c36cc0738e70da71b4e0e71ce1b4e369c0e6731cce61cce6399ce039e1b86cd86db0dac369ad0dc786ce600
  decide +kernel

theorem part_lllrrrlllrrrrllllrr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lllrrrlllrrrrllllrrl part_lllrrrlllrrrrllllrrr

theorem part_lllrrrlllrrrrllllr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lllrrrlllrrrrllllrl part_lllrrrlllrrrrllllrr

theorem part_lllrrrlllrrrrllll : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lllrrrlllrrrrlllll part_lllrrrlllrrrrllllr

theorem part_lllrrrlllrrrrlllrl : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad2bcd1e31ad1ae3b360d9b1c6cd8e0dc76686b638d6c703b1d1b38d9c1ce399b01cb9c6c6a6cd3636660e5b334d99a6b03ada6ce06dce00d5e34e9a363d1d986b4e35a707c3a8d69c6b4e0733670d78e0356acd69b06ad5ae636c07ce0f8e00
  decide +kernel

theorem part_lllrrrlllrrrrlllrrl : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1db361da60f66c1e83a6730d5a98d5cdc6c39c7381ab6cd8738e701d6ce1b8e0ed9b0e71b01ce36366d86366c6b4d836c6c6cd866cd8d9b0e0d9cc6cd31b3635a6c1b36366c3366c6cd860d99ad86b66c1b38d9b0e3671b361e06d33635b360d9b1b361c6cd8d9b0e01b9c6e0d9b0da6d1b361ce39c1b36366c35b0d9b1b361b40dce39c1b361b3639c39c738366c6cd871b36366c3603b31b2738e70e718d9b1b1b31b6363981dc6c3539c6c6cc6cd8d8d9b0d9b1a6b800
  decide +kernel

theorem part_lllrrrlllrrrrlllrrr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b6e361d9c0ed9b0ecc0f61c7530e5b298d5b670d9b06ccb5b361ce3701bb1b0ee63981b36366c6c3671ad360d9b1b361c6cd8d9b0e0d9b1b36386cd8d69ad06cd8d9b0e366c6cd870399ac6cd9b06cd98e366cd1c1b335a365b360e66cc71ccd98e01d98e6366c738738e7073636398dc6c6c0db8e1b386cda366c39c738366c7361b386cd8db0e603b1a738e70e71b0d9b1b1b36341d8d39c738738d86cd8d8d9b1a00
  decide +kernel

theorem part_lllrrrlllrrrrlllrr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lllrrrlllrrrrlllrrl part_lllrrrlllrrrrlllrrr

theorem part_lllrrrlllrrrrlllr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lllrrrlllrrrrlllrl part_lllrrrlllrrrrlllrr

theorem part_lllrrrlllrrrrlll : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_lllrrrlllrrrrllll part_lllrrrlllrrrrlllr

theorem part_lllrrrlllrrrrllr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ec9d986ccec8764ec8d97641b38d83b363351d9b19b21d9b19a3b363341b360eec8f43d91e839c6c1d9b19cc8ecd8cd990ecd8cd91d9b19b20d69b03d699b3630eb66c60eb63366c61d6cd8839c7383b38b47665a1d968ecb41b3607d91e87b23d073391d968ecb43b2d1d5a0e71b00d9b0d66b1cce9866cd89acd63a674c3366c474ec3ad0cd9c4eb1d61d9ac19b3630760
  decide +kernel

theorem part_lllrrrlllrrrrll : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lllrrrlllrrrrlll part_lllrrrlllrrrrllr

theorem part_lllrrrlllrrrrlrlll : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b358da73835a6cd83b61d839726b91ae4da1e391b36366c366c6c0f1e1ae37078f0db1da07339e0e67381cb93972397272e60dd1b4371b1b361b8e70dc6c0366b874da1ad8d6c366b41cd8e70e706ce363661e38e63969b3341b36359b0d6c6cd8366c6cd86b6366c0d9b1acd6873c366b80d726b473a361ad368d69b40e9c6d3a1b38e6366d1b3600db3878789e8ed839e0fb0781b4ccd7631d1a366726cd8d9c06cb98d972366b0e713666cd86ce36706b6369c7307635b0ec760359a74ce63a71cc0d9a6cd86b4d66cd00
  decide +kernel

theorem part_lllrrrlllrrrrlrllrl : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd33669b0d96cd8c36c359ab1ab5a61b0d69ab6661ad86b383a6726d38c6cd60d666ccd86cd8d8cd9b1b3861acd58d9b199b398da3073c35699ad3839e1accd6606b98d6a35a7439726b91d368359b38d80d672c6d61ad363986b936369b0d66c1b361b4e1ad8ccd9b198d66d2c3659b36331ace58366669b334d872d3599a1b33366668d66cb0399a6d38e60d6c6d80
  decide +kernel

theorem part_lllrrrlllrrrrlrllrr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3636366c6cc366c66cd8d60d9b0d9b1b1b363661b363366c706cd8359ac6cccd99a1b8e706b358d999b3634366c0d726d1ad3a1cb98d68d72741b34d9b1cc0d969c6cd8d6d06cd8d98e366c6cc706b4cd9a6c366c6b19b36366381bc35d836666c7334db03c6ec1b334e365a701ccdb1c365b30e5cc6b64399ce1cce987339c397303671cc6cd8d9b00d969b38cd1acd686b3658d9ac1b36359b0d69ad0d69b3346b4d681cb4e6721b3636c1b3638d8d9b1cc6c36669b33360d9b19a6cd8d8d872cd9b19a0d99b1cccd86cd8d99b06cccd8d99a6c359a6ccd80dac71b4c735a3636b1c0d9cc6b580
  decide +kernel

theorem part_lllrrrlllrrrrlrllr : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lllrrrlllrrrrlrllrl part_lllrrrlllrrrrlrllrr

theorem part_lllrrrlllrrrrlrll : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lllrrrlllrrrrlrlll part_lllrrrlllrrrrlrllr

theorem part_lllrrrlllrrrrlrlrl : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x79c3cd0e639698d73879c1d8c6d368d9c6ce0d6c6e1b3639839c6cd87360798f30d68d9d86ccd6a1b8ec3671ad073a399b439c733600e9969ec3c3366a6359d86b368ec1cd6a1ce2799cc35a6cd83b336473398d69b03a6ce1b600
  decide +kernel

theorem part_lllrrrlllrrrrlrlrrl : start.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cccd99a6cccd66c0d6b3669b36036d9a6cd81d9835b66c3b3606db360f6075938e9c0ec6cd86d35a6b0e6cd81b3636c6da06acd6cc6d9c0db581acd8d69366c6cd88d9b1b19b3635a30d9b26b63646b3366c6c30d99ac9b3636661b334d9c6b0d86b35359a606b6cd8738e7035b5b0d9b035b670dc706db361b360366c6cd8c6cd8d69ad06cd8d9b0cd69ad1b3621b36369366c6b358366c6cd866b35a366c41b363563666cd83671b3871ad36367183666b1ab66c1b36366c335a6c6cd8c00
  decide +kernel
