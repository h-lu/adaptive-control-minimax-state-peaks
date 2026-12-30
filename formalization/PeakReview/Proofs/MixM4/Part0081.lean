module

public import PeakReview.Proofs.MixM4.Part0080

/-! Mixed root 4, leaves 1591424 through 1611165 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllllrrrrrlrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd366c366c6cd83366c6cd86cd366c18d9b3586cd86d359b30d9c0e71b1ce386cd8d9b636c06cd86cd8e71b0d9b1b360c6cd99ce30d9b1b361b0d69b339c686cd80d66cd86d856b668e29acd9a366cd0cd6cd1d146cd8d9b0d9b1b360b366c6cd86b366c14d9b1b361b36366c1a9b36366c366c6cd8303670
  decide +kernel

theorem part_lrrrlllllllrrrrrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3366366c6cd8366c366738c6cd8d9b06cd836b3661b366c36b41b359b30dad1b039c66cc6ce6c366d86cd873c06d9b0d873c3639c6366e3706cdb1b60366c1cb9368e67626b4366e1b1b1b6c36c370d9b03666c72f135a1ce36336c6d86c6b40366c6cd86cd8d9b066cd8d9b0d9b360a6ccd98d9b1b360d9c3666cd1acd9b061b36366cd8d9b0359b1b4d8358d9b1b361b36366c1639c6738c6cd8d9b3701ae4da1b36371b86c366c6cd8369b00e9b61ce0
  decide +kernel

theorem part_lrrrlllllllrrrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllllrrrrrlrll part_lrrrlllllllrrrrrlrlr

theorem part_lrrrlllllllrrrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0db1b360b35b1b361b36c16366c6cdb1b606cd8d9b071b36366c366c6cd82c366c6cd86cd8d9b059b36366c35b1b360b1b636c39d0e71ce0d9b1b360dc366d8db06ce706cd8d9b070369ad873859cd8d8a6cd8d9b0d66cd82cd9b1b361b35a146cd8d9b0da6d82cdb1b361cd858d9b1b361b36366b05b1b36366b0d9b1b360b039369ad86e15cd8d8a6cd8d9b0d6c6cd82cd6c6cd86cdb051b36366c366d82cda6b61cd85366c6cd86cd8d9b059b36366c35b1b360b06e38ae54d9b361b615b68e28e6d1b166e38a6cd8d9b0db1ad82cdb1b361cda16068
  decide +kernel

theorem part_lrrrlllllllrrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllllrrrrrlrl part_lrrrlllllllrrrrrlrr

theorem part_lrrrlllllllrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllllrrrrrll part_lrrrlllllllrrrrrlr

theorem part_lrrrlllllllrrrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ace366c6cd8359b1b36366c0d6b361b59b036b361ad66c1d3a0d6a6c6cd8763b0d8e39726d11b4d8d9b0ec761b19b34a1b36366c35a6c6cd8366c6cd86b4d8d9b01b36366c356a6c6cd8366c6cd86b4cb643666c6cd8d9b06ccd8d9b1b3600d69b46cd8359b1b36366c1acd8d6cd81ad66c35acd81ad66c35b3360e9d06b9c6c6cc366c359b363661b4366c6cd86b2d9b06cd8d9a3596ca0d9b1b361acad91acd656ca1b336366c6cd83666c6b66c01b360
  decide +kernel

theorem part_lrrrlllllllrrrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cad90d99b1b36366c1b34d8d9b1b3603666c6cd8d9b06cd36366c6cd81ad99b0d6cd3603666cd8d9b06db0d86cd8d9b1b360d9b06b536a35a6c39c6c71ad35a236996b4d86e363366c506b2d9b0d9b15b3628d95ac9b362b66c50d9b1b361ab5356a35a6c1b36366c35a6c5b32035a6b4366c6cd86cad9472b4d95b286cd358d9b1b360d9b1b31b2d9b01b36358d96cd8366c6cc6cad0d66cd3586ccd9b1b301b34d9b1b360cd66c6cd8d9b058d6cd8d986d8d86ccd9b1b360d9b0356cd8d61b361b34d9b1b360b1b36366c36695aca365a6cd2b59406d360
  decide +kernel

theorem part_lrrrlllllllrrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllllrrrrrrll part_lrrrlllllllrrrrrrlr

theorem part_lrrrlllllllrrrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9a6b1b36367306cd358d9b1b3603669ac6cd8d9b06cd358d9b1b3606cd9b1ac366cd3580d999ad368738d8e371d86c706cccd998e71a673a36306cd8d9b0d9b1ad360d9b1b361b2d9b01ad368d69b0e9d1b871cba4e974835a6d1ad361ce39c38e71b1c0d9b1b361ae4d8d69b06cd8d9b0d69b1ad3600d9b1b361b6366c0d9b1b361b2d9b06cd8d9b0d96c86ccd8d9b1b360d99b1b36366c06cd358d9b1b360d9a6b1b36366c0d9b34d61b3669ac06b3666cc36d1b0d669b34d9a1b360d9b1b361b2d646b66c365b20d6cd8d986cd8d86ccd9b1b360d9b06cd8d9b0d999ad360d9b1b361b32d9901b360
  decide +kernel

theorem part_lrrrlllllllrrrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b66c371b0d9acd86ce0d9b1b361b2d9b06cd8d9b0d96c8366c6cd86cb646cb66c365b286cd8d9b0d9b1b360d9b1b361b36366c0366c6b1b36366c1b361b36366c366c6cd831b339c6c6cd8369ad86c359b1b39c366c1b3606cd366c6cd8366c359b1b36366c18d6cd8d986d8d6c361b339c6c6cd839b46c035a6c366b361b361b33669ac36706d9a371b0d6cd86ce06b66c371b0d9acd86ce0d9b1b361b2d9b06cd8d9b0d96ca06cd8d9b0db1b360b35b1b361cda14d9a6c6cd8d9b06cd86cd358d9b1b360c3669ac6cd8d9b059b363668d6c6cd82c6ccd9b1b360d9b0d9b1b36366c1b3601b360
  decide +kernel

theorem part_lrrrlllllllrrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllllrrrrrrrl part_lrrrlllllllrrrrrrrr

theorem part_lrrrlllllllrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllllrrrrrrl part_lrrrlllllllrrrrrrr

theorem part_lrrrlllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlllllllrrrrrl part_lrrrlllllllrrrrrr

theorem part_lrrrlllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllllrrrrl part_lrrrlllllllrrrrr

theorem part_lrrrlllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllllrrrl part_lrrrlllllllrrrr

theorem part_lrrrlllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllllrrl part_lrrrlllllllrrr

theorem part_lrrrlllllllr : start.l.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllllrl part_lrrrlllllllrr

theorem part_lrrrlllllll : start.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllll part_lrrrlllllllr

theorem part_lrrrllllllrlllllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1f32d91d99b219d4eb423b666c8d6ccd90cead1d5a10
  decide +kernel

theorem part_lrrrllllllrllllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x758ed0ce744ecd871cc76c3b0ecc76036c6d871d4ec31ce3639c6c0ecb4765a0d5ab63659b0e743b3347686c1b2bc71d3b07635b0dc06e83768db0e3b1d6861b36358d71ac6b4359b1b361b38b6c39978366c06ae71b8768db0e0d9a6c6cd8d86ccd6c35a678e39806cd8d9b0e6c6c738d8366c6cd86cb6639c6c06f0e70ee1c3e1b878e0db33646b6cc1b1b3636b43671d8367076668db5a0db33646ec0dc7380e71d387386e39c3c706db235b0d8d9b1d86cce1b30ecb46db219bb0dc3980ec7619ce8c738d8e71d8ec06ccec7618e71b1ce3600
  decide +kernel

theorem part_lrrrllllllrllllllrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x73e0e9e0eb6361d9b039b66c39d074f6076d83b6036ccd986db306e1b38db8399e0d786e06d99a35c9c6cd9b1b035b363661ad38d9b4d9a03a6e874f00e78763873873c3a783b361dc06db30db0dc3671c72e1ae360db33661adb306c6ce36cd60d9c6da0dc6c03b1b61b1d63ab431e36398ecd871b635b01ccd8ec7618e6c6c738d80eccd98e9c1cdb31ce06ce6c359cc1b34e4d9b1e383a9b6681d4db343666b646ce366cd366036e3c0ea6d6a1e06f439e0ed8760ecb4e706da6c1adad0d5b036ccd91b4d8d6cd36606d99b30da6c6d6681cf0e9c1d968d5b3669b3036ccd91b6b3580de1cf0073a2d93a7874ec1acd383a75866e2770e3b1b60ec71d8ec00
  decide +kernel

theorem part_lrrrllllllrllllllrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b2cd969d386ccd939c1d3ac1ad99b30d5b363660dc0e7466c9d6c3b360ed361d8359ce1b2d39c1d3a039d43d968eccd90ce74476ccd986b666cc1b1d4ecb0c18
  decide +kernel

theorem part_lrrrllllllrllllllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllrllllllrrl part_lrrrllllllrllllllrrr

theorem part_lrrrllllllrllllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllrllllllrl part_lrrrllllllrllllllrr

theorem part_lrrrllllllrllllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllrlllllll part_lrrrllllllrllllllr

theorem part_lrrrllllllrlllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab569b3636686ad366c6cd06c6b6674e30d9b33660c37166ad3669b30d5a6d9836359b33661acd99b3060
  decide +kernel

theorem part_lrrrllllllrlllllrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c35b1ccd8366c6cd86b635ac0d66cd3661ab4d9a6cc0e66e1b635b0d8738e639c7307336399b839c6c7363606d99b235b336603b33661b3635a6c35ac1ad99b30d6a6d07359b361b366c0ec6b668db01b6673a30d69b1ad35a1ae3666b40d5b363661b3635a6b0d66ccd80d9b1b361ad9a365b341b36366c35ac6cb6600
  decide +kernel

theorem part_lrrrllllllrlllllrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3636c6d86c366c74e360d9ce1b39c1b3639c6c0dce339c61ad99b303ad1d99a19d3a8c79c3cc35b1acd83b361d9c1d69b0db6406d8d6c363ac768639c738769b0e36c6b601d968f38cd903b337186cd8d69b0d9acd81b666cc366c6cd86b581b36366c35b1ccd8366c6cd86b4d6b01e7619ce30d69b1b363ce1b06cd358d71b1b36036cd8ec76186cd8d9b1ad0d9b1b3636680e71d3a1ce370738e70dc6c7307336399ce0e71cc7363600
  decide +kernel

theorem part_lrrrllllllrlllllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllrlllllrrl part_lrrrllllllrlllllrrr

theorem part_lrrrllllllrlllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllrlllllrl part_lrrrllllllrlllllrr

theorem part_lrrrllllllrlllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l (by decide +kernel) part_lrrrllllllrllllll part_lrrrllllllrlllllr

theorem part_lrrrllllllrllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d993ce8dc30dd42ed731ae4335b36399cc1c3b4c5d726c218dea28
  decide +kernel

theorem part_lrrrllllllrllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrllllllrlllll part_lrrrllllllrllllr

theorem part_lrrrllllllrlllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b5b34668cd6b66c6cd838d99b36366c1d0eccd19b5b1ad0c18f3a8cd139b363639c1d99b341d366cc6ce703acd8d9ac06d9a7239b3639c0d5a6b4e606d4db360d726cdb0366e37036c9ab5c86dc07533ad368637463ac766c1ad35b074e06cd8e4db22b543d962d0
  decide +kernel

theorem part_lrrrllllllrlllrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d6d334668eb366c763b0c359b36366c0cf3a3346ec7619d3a3060
  decide +kernel

theorem part_lrrrllllllrlllrlrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x73b0ce718e71b636c1d8e8ecd86db300ed1b61b1d8eb431ccd8e9c6d8d6c03b336479c66e20dc5a6cb4dc3666cc6e0ecc765a0d66cd86cb4d9b1b36073a073b0cdc4f3879c1b5a6b436d981b3364e743666c9ce83b31d9680753b2d03b8cd91b363669ce0d9b1b363581b6673a30d9b1b361b36359b01b3c7839c73b0399b1ce39c0d9b1ccec7606cd8e71cc06d9b0dc3b4c769c0d9b634d9b0759a6b4db00e7619b63b074e3c0dc73876c70f306f0e783b36361d69b01da3b0d8d9c730eb1b6cc1b1cb8e5c35c6c035b1acd86c753b3431b58eb83ac70738e7436c6b61b0e71ce1b8dc39c00
  decide +kernel

theorem part_lrrrllllllrlllrlrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cad99b1c6b0dc66c9ce3ac768359b1b2d361ceb4039d683a5b3366c3a358636746cf306e3b307336366c1ad8e3635b1c39c7381d4ea2b650
  decide +kernel

theorem part_lrrrllllllrlllrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllllllrlllrlrrl part_lrrrllllllrlllrlrrr

theorem part_lrrrllllllrlllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrllllllrlllrlrl part_lrrrllllllrlllrlrr

theorem part_lrrrllllllrlllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllllllrlllrll part_lrrrllllllrlllrlr

theorem part_lrrrllllllrlllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1adc92
  decide +kernel

theorem part_lrrrllllllrlllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrrllllllrlllrl part_lrrrllllllrlllrr

theorem part_lrrrllllllrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrllllllrllll part_lrrrllllllrlllr

theorem part_lrrrllllllrllrllllllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b8ad99c9d366c1b33663b31d981d9c36ccd906b66c6ce0d5b8d8d9b03a750366c6cc6ccd985b3366c6cd81b33663666cc2e5b36366c06ccd9ad0b5b34d60d66b45b59b01acd68b5b3635a0d66b45d6c6c0ecd85d99a1d62ecc0763b360e760bc75b06f04d9ad1b616b64da236cd86c6d9b0d86d9b0db0db346c0ecd87587663acc175b0ec3b1d826cd8d9b0b5a6b446cd8d9b0d99b4c366c6b46b4366c6cd86ccd986cd8d9b0d6803a9e58669e5b31b83b336637036cd8d686b36cc0d999d98d9b06ccd3d1d981da63b33901ad35a2d9b135a396c6d86ccd8d6c0d69ac5da61b362ecc1b62eb0d9740dd86c5b8d89b638b6711b34e66c1ce39c2e71b1366c5b36236b46d1b361b66c35a36c6c00
  decide +kernel

theorem part_lrrrllllllrllrlllllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b9b30d67383b31d983ac7666870e9db07663b81d69ad1cec0e6b8d98dc06d6c731e3c0e9db035b1b1d68d9b06cd8d98f879803b385d274e3b1e60b9c73c11d7382ed84d9d385b39c21cb4e746c5b8e23c9749e63cc39d82f1e1b841b638d66c6d83b1c768e83669ccd87334eb471d8e00
  decide +kernel

theorem part_lrrrllllllrllrlllllllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d98db3360dd0e744e6cd8d9b0f476c074eb9c06b4d8eb46cd83671b31e3b301d676366c0e6ccf1d80e5b36366c1b3366c6cd803cce705d9b82763b0f3879c0bc71da3b60475d3a0ceb9c1366c6b4758ec173670ed1e087718bc93cc767074ec178ed839c23cdb0dc179d1c2766c3b360f4e875a740bad875b078ed68106dc3b0e669b66c1ccdb603ce1d86b66c6cc3b4e03c71cc6da38f187638e635ce39c1e1e70e00
  decide +kernel

theorem part_lrrrllllllrllrlllllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllrllrlllllllrl part_lrrrllllllrllrlllllllrr

theorem part_lrrrllllllrllrlllllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllrllrllllllll part_lrrrllllllrllrlllllllr

theorem part_lrrrllllllrllrllllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6e2d3b61dc1d3b06b6cc359cc39d0356cc6d45b36272b991b6370e6c6d81b36366c3666cd82dc7384e6c785ad93688d9ad86c6e361acd636366c06ce2e64e65ca366c39d86e16f0d89b35a36c2d6cc6d11acd9a039d619ce27670e39c3b68766c1d98db406cd8b4d9c5b388d9b867626b4d68d8b6c9b10e569ab46cd8b936716ce20d6c733986cd8d9b00
  decide +kernel

theorem part_lrrrllllllrllrllllllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6d99b30d9b0dc3b1d9863c73876d83b381d66c6e0e6cd8d835b66c1ad39c03cf05e626cdc2ec4767382ecdc139d874f306767360874b4dc71723b8e1792763b3839d82f368f041b8e39b1b836c71ad8d8e6c0d9ac6cd366c03b87987636d06b6c366c39d0738e63b63870e7874e1d9b583b4d8072d3a5c8ee172766d0bce10d5ad1cb4f49748366c73366c6e06cd8d9b300
  decide +kernel

theorem part_lrrrllllllrllrllllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllrllrllllllrl part_lrrrllllllrllrllllllrr

theorem part_lrrrllllllrllrllllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllrllrlllllll part_lrrrllllllrllrllllllr

theorem part_lrrrllllllrllrlllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6e3a58f1b0d9a730d6cd8d986b9b381d3a86f30dd837587a076663d0eccd1790e9c752e80e9c752c7351ab53986b9b30d99cc3c9d998367638ed1d80eccd1b6cc1b86763a3b1d00d6c6ad874eb0753b0d874f43a9e0ecd86e0f1ac7a381ccec760ec66e0ea71d63878dc1b8d63980
  decide +kernel

theorem part_lrrrllllllrllrlllllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad6d986ce61ceb0758db334370395c72b878bb0d97072e3570d71ac1cad35a8db1e1b3636366c0d996ca6b46dc36c399a6d9b07336d800e746675b0f30dad361adb3035b661b361d3b301acd635c6b0d71ac6b360d9ccd9b1b81ab4d68db19acd8d6c00de1ce1d6c3ad81d6c3d0db5a1ad81d68dc36ccd986e0e787383b3347b381d99a3d81bc39e01ce3a70eb61c39b1ce0db3346db306c6e38e7076668f436ccd987839c74e00
  decide +kernel

theorem part_lrrrllllllrllrlllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllrllrlllllrl part_lrrrllllllrllrlllllrr

theorem part_lrrrllllllrllrlllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l (by decide +kernel) part_lrrrllllllrllrllllll part_lrrrllllllrllrlllllr

theorem part_lrrrllllllrllrllllrllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ceb0ad9c6cc7670e71b06cd8d9b0f361d9b01b5b1ad0d6cd8d981b3339c6c6cd836669ce3639c6c0ed31d9680d99b31b336616cd8d8d9b1b3606cce635a2d69c6cd8d9b01ccd9b0b5a6cd8d9b0359ad16cd9a6cd01acd68b96cd8d9b0359b16b66c6b603b16b66c6ce0762db3636806cd8e71ce0d66cd82ec766c1bb04e6c785ad93688d9b1b361b661b36366c361b36366c366cc366c6cd86d80e71b1ce361ce33ad185d98ecc3ac75826cd8d8b5a6b11b36366c366c71b33660d9b1b361b3359ac0d9b1b361ad38d99b06cd8d9b0d66cd800
  decide +kernel

theorem part_lrrrllllllrllrllllrlllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ab659b26ccd98e71cc1d3b3341ab64e0d9b1b31b3636174e3b1d0d9b0d9ac6ad41b363663666cc2d9b1ad1b36366c06b69b22d66b1b36366c0d5ad916b4d9b1b3601ad2da5b2356b45b3366c6cd80e972d91d62d6cd8d9b00763639c3533b1c763b06cec706366c6c69b36366c36d03666c6a6733a6c367630c6cd8d8d9366c6cd86cd80ec761cc73896b4d8d6c47336394b66c6c6c80
  decide +kernel

theorem part_lrrrllllllrllrllllrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrllllllrllrllllrllll part_lrrrllllllrllrllllrlllr

theorem part_lrrrllllllrllrllllrllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d99b0d6cd8d983a7583a76618e9b36366c3b361d9ce01d63b35b1b601d69b46cd8d9b03b33663ac738d807666c75b0e703a6cd8d8eb61d6c03666ce6366c1b334e71ce1b3600f1e878ed8179c6e09b36366c399cc7339833b61d876c3ad81878e3b61db033cb69b606366c6b473398d9b05b363663b361d83073c362f24d9c738dc1b36178ed839e08f1db07385e74709ce39c39c7383671d3ad02eb61d9b078ed68106cdb1b4373839c731b36366c1d38d9b1b36035d3a1e706ad9b1b360db363680dce1c78e1cd9b38370db61c1ad9b0e5c8dad86b439c69b4d86e370e8d9ce1e073366c36c66e63800
  decide +kernel

theorem part_lrrrllllllrllrllllrllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d3b30e3c4db3634ec474db1b38767383b3601b33399366731e639c06ccec4d6c8366c6cd86ce6178ec3c76c09b36366c366c2d9b1b361b366c11b3635b0e5b0db1b61ad9b0369b46d361b8dc3a356e381b36366c36c66ce5a01b636364b66d8733984d9b1c6c9b636366c0d999b25b36364e6c6c26cd8cda4d6c71ad3601e3c32f1e86e13b1ce1ce1a5d8ec3b1d8371cec08da6b1b98d86cd9371a39b35b06d8d80ed87869763b0e63649b363535b31b1b8c80
  decide +kernel

theorem part_lrrrllllllrllrllllrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrllllllrllrllllrllrl part_lrrrllllllrllrllllrllrr

theorem part_lrrrllllllrllrllllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllllllrllrllllrlll part_lrrrllllllrllrllllrllr

theorem part_lrrrllllllrllrllllrlrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x73a33c4ecda8766c1da6c36d981ad3a6cd83666cc74e83b1e5a035b31b45cdb41ad98da2db606d8e2dc369c5e06cd8d9b0d99b360b69ad86cd8d9b03666cd872d985cda366c6cd80d9b1b35a16d3671b3606b4d6c8b66d35a01b32e5395ca366c39d61b866ec3626da38b5b27446cd8d9b0d8d9ad1b0d9b1b361b1ad366c3600
  decide +kernel

theorem part_lrrrllllllrllrllllrlrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ad66d9b072d39c1d3ac1b666c366cd8d9b039c0d99b361ad985b635b1b3606ccd9b0d6cc2f1b4d6c06cdb0b9ad9835a6d16db01b36366c3666cd83366c6cd86cd8d9b0366c6cd86ccd9b066b6366c366c6cd80d6b4d6866cd6366c6cd81acd6cc335a6cd8d9b006cd9b0db0b67139974c8d9ad86c6e361b38d9b0d8e6d1b0399b1ce361b339872763b360dd8391b35a368b5b31b446cd8d9b0d8d9b1b361b0d9b1b361b1b36366c3600
  decide +kernel

theorem part_lrrrllllllrllrllllrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrllllllrllrllllrlrll part_lrrrllllllrllrllllrlrlr
